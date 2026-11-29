module
public import Solution
@[expose] public section

/-! # A nondegenerate fixed-recipe front contraction

The level-`n` simplices are Boolean labels on all ordered triples of vertices
of the standard `n`-simplex, including repetitions. Faces and degeneracies
restrict labels along ordinal maps. A horn determines the bit on every triple
contained in a visible face. Give invisible triples value true when filling a
3-horn and false otherwise. We specialize the original four-path front
contraction to four identity paths at the all-false vertex. Its distinguished
front face is marked while the other three are all false. No degeneracy can
have that boundary. This is a geometric test of the specified filler recipe,
not a lambda model or the exhibition of a nonzero homotopy class. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan.BooleanHorn
abbrev V (n : Nat) := Fin (n+1)
abbrev Lab (n : Nat) := V n → V n → V n → Bool
def pull {n m : Nat} (f : V n → V m) (s : Lab m) : Lab n :=
  fun a b c => s (f a) (f b) (f c)
def up (i x : Nat) := if x < i then x else x+1
def dn (i x : Nat) := if x ≤ i then x else x-1
def δ (n i : Nat) (x : V n) : V (n+1) :=
  ⟨up i x.val, by unfold up; split <;> omega⟩
def σ (n i : Nat) (x : V (n+1)) : V n :=
  ⟨dn (min i n) x.val, by have := x.isLt; unfold dn; split <;> omega⟩
theorem pull_comp {n m l} (f : V n → V m) (g : V m → V l) (s : Lab l) :
    pull f (pull g s) = pull (fun x => g (f x)) s := rfl
theorem pull_id {n} (f : V n → V n) (h : ∀ x, f x = x) (s : Lab n) :
    pull f s = s := by funext a b c; simp [pull,h]
theorem pull_ext {n m} {f g : V n → V m} (h : ∀ x, f x = g x) (s : Lab m) :
    pull f s = pull g s := by rw [funext h]
macro "ordinal_calc" : tactic =>
  `(tactic| (intro x; apply Fin.ext; have hx := x.isLt; dsimp [δ,σ,up,dn]; (repeat' split) <;> omega))
def S : SimplicialSet where
  Simplex := Lab
  face n i := pull (δ n i)
  degen n i := pull (σ n i)
  face_degen0_eq s := by rfl
  face_degen0_succ s := by rw [pull_comp] <;> apply pull_id <;> ordinal_calc
  face_face _ _ _ _ h1 h2 := by rw [pull_comp,pull_comp]; apply pull_ext; ordinal_calc
  face_degen_lt _ _ _ _ h1 h2 := by rw [pull_comp,pull_comp]; apply pull_ext; ordinal_calc
  face_degen_eq _ _ _ h := by rw [pull_comp] <;> apply pull_id <;> ordinal_calc
  face_degen_succ _ _ _ h := by rw [pull_comp] <;> apply pull_id <;> ordinal_calc
  face_degen_gt _ _ _ _ h1 h2 := by rw [pull_comp,pull_comp]; apply pull_ext; ordinal_calc
  degen_degen _ _ _ _ h1 h2 := by rw [pull_comp,pull_comp]; apply pull_ext; ordinal_calc
/-- Two descriptions of the same vertex in distinct faces have a common preimage. -/
theorem common {n i j : Nat} (hij : i < j) (hj : j ≤ n+2)
    (a b : V (n+1)) (he : δ (n+1) i a = δ (n+1) j b) :
    ∃ w : V n, a = δ n (j-1) w ∧ b = δ n i w := by
  have he' := congrArg Fin.val he
  change up i a.val = up j b.val at he'
  have ha := a.isLt
  have hb := b.isLt
  let u := if a.val < j-1 then a.val else a.val-1
  have hu : u < n+1 := by
    unfold u up at *
    split at he' <;> split at he' <;> split <;> omega
  refine ⟨⟨u,hu⟩,?_,?_⟩ <;> apply Fin.ext <;>
    dsimp [δ,u,up] <;> unfold up at he' <;>
    split at he' <;> split at he' <;> (repeat' split) <;> omega

theorem compatibleLt {n k i j : Nat} (L : Horn S n k)
    (hi : i ≤ n+1) (hj : j ≤ n+1) (hij : i<j) (hki : i≠k) (hkj : j≠k)
    {a b c d e f : V n}
    (ha : δ n i a = δ n j d) (hb : δ n i b = δ n j e) (hc : δ n i c = δ n j f) :
    L.facet i hki a b c = L.facet j hkj d e f := by
  cases n with
  | zero =>
    have hk := L.missing_le
    omega
  | succ m =>
    obtain ⟨x,rfl,rfl⟩ := common hij hj a d ha
    obtain ⟨y,rfl,rfl⟩ := common hij hj b e hb
    obtain ⟨z,rfl,rfl⟩ := common hij hj c f hc
    have h := L.compatibility hi hj hki hkj hij
    exact congrArg (fun (t : Lab m) => t x y z) h.symm

theorem δinj {n i} {x y : V n} (h : δ n i x = δ n i y) : x = y := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change up i x.val = up i y.val at he
  unfold up at he
  split at he <;> split at he <;> omega

theorem compatible {n k i j : Nat} (L : Horn S n k)
    (hi : i ≤ n+1) (hj : j ≤ n+1) (hki : i≠k) (hkj : j≠k)
    {a b c d e f : V n}
    (ha : δ n i a = δ n j d) (hb : δ n i b = δ n j e) (hc : δ n i c = δ n j f) :
    L.facet i hki a b c = L.facet j hkj d e f := by
  by_cases h : i = j
  · subst j
    obtain rfl := δinj ha
    obtain rfl := δinj hb
    obtain rfl := δinj hc
    rfl
  · by_cases hl : i < j
    · exact compatibleLt L hi hj hl hki hkj ha hb hc
    · exact (compatibleLt L hj hi (by omega) hkj hki ha.symm hb.symm hc.symm).symm
/-- Some visible face prescribes the specified bit at the indexed triple. -/
def Prescribed {n k} (L : Horn S n k) (a b c : V (n+1)) (bit : Bool) : Prop :=
  ∃ i : Nat, ∃ _hi : i ≤ n+1, ∃ hk : i ≠ k,
    ∃ x y z : V n, δ n i x = a ∧ δ n i y = b ∧ δ n i z = c ∧ L.facet i hk x y z = bit

theorem functional {n k} {L : Horn S n k} {a b c} {s t}
    (hs : Prescribed L a b c s) (ht : Prescribed L a b c t) : s = t := by
  obtain ⟨i,hi,hm,x,y,z,hx,hy,hz,rfl⟩ := hs
  obtain ⟨j,hj,hn,u,v,w,hu,hv,hw,rfl⟩ := ht
  exact compatible L hi hj hm hn (hx.trans hu.symm) (hy.trans hv.symm) (hz.trans hw.symm)

noncomputable def fill {n k} (L : Horn S n k) : Lab (n+1) := by
  classical
  exact fun a b c => if Prescribed L a b c true then true
    else if Prescribed L a b c false then false else decide (n=2)

theorem spec {n k} (L : Horn S n k) {i} (hi : i ≤ n+1) (hm : i ≠ k) :
    S.face n i (fill L) = L.facet i hm := by
  funext x y z
  let v := L.facet i hm x y z
  have hv : Prescribed L (δ n i x) (δ n i y) (δ n i z) v :=
    ⟨i,hi,hm,x,y,z,rfl,rfl,rfl,rfl⟩
  change fill L _ _ _ = v
  cases h : v with
  | false =>
    rw [h] at hv
    have hn : ¬ Prescribed L (δ n i x) (δ n i y) (δ n i z) true :=
      fun ht => by have he := functional hv ht; contradiction
    simp [fill,hn,hv]
  | true => rw [h] at hv; simp [fill,hv]

noncomputable def K : KanComplex where
  toSimplicialSet := S
  fill := fill
  fill_spec := spec

theorem skips (n i) (x : V n) : (δ n i x).val ≠ i := by
  dsimp [δ,up]
  split <;> omega

theorem unseen (L : Horn S 2 0) (v : Bool) :
    ¬ Prescribed L 1 2 3 v := by
  intro h
  obtain ⟨i,hi,hm,x,y,z,hx,hy,hz,_⟩ := h
  have hx' : (δ 2 i x).val = 1 := congrArg Fin.val hx
  have hy' : (δ 2 i y).val = 2 := congrArg Fin.val hy
  have hz' : (δ 2 i z).val = 3 := congrArg Fin.val hz
  have := skips 2 i x
  have := skips 2 i y
  have := skips 2 i z
  omega

theorem marked (L : Horn S 2 0) : fill L 1 2 3 = true := by
  simp [fill,unseen L]
def zero (n : Nat) : Lab n := fun _ _ _ => false
def origin : S.Obj := zero 0
noncomputable def idEdge : K.PathSpace origin origin := K.reflPath origin
theorem idEdge_zero : idEdge.simplex = zero 1 := rfl

theorem comp_zero {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (hp : p.simplex = zero 1) (hq : q.simplex = zero 1) :
    (K.compPath p q).simplex = zero 1 := by
  let L := K.compHorn p q
  have hnot (x y z : V 2) : ¬ Prescribed L x y z true := by
    rintro ⟨i,_,hi,u,v,w,_,_,_,he⟩
    change (if i=0 then q.simplex else p.simplex) u v w = true at he
    split at he
    · rw [hq] at he; contradiction
    · rw [hp] at he; contradiction
  have hfill : fill L = zero 2 := by
    funext x y z
    simp [fill,hnot,zero]
  change pull (δ 1 1) (fill L) = zero 1
  rw [hfill]
  rfl

noncomputable def base := K.compPath idEdge (K.compPath idEdge idEdge)
noncomputable def front := K.pentagonInnerRightFrontPath2 idEdge idEdge idEdge idEdge
noncomputable def target := K.reflPath2 base
noncomputable def witness : K.Path3 front target :=
  FixedRecipe.frontOfPentagon K idEdge idEdge idEdge idEdge
    (K.pentagonWitness_native idEdge idEdge idEdge idEdge)

theorem base_zero : base.simplex = zero 1 :=
  comp_zero _ _ idEdge_zero (comp_zero _ _ idEdge_zero idEdge_zero)
theorem target_zero : target.simplex = zero 2 := by
  change pull (σ 1 1) base.simplex = zero 2
  rw [base_zero]
  rfl
theorem front_mark : front.simplex 0 1 2 = true := by
  exact marked (K.pentagonInnerRightReflHorn idEdge idEdge idEdge idEdge)
theorem front_ne_zero : front.simplex ≠ zero 2 := by
  intro h
  have e := front_mark
  rw [h] at e
  contradiction
theorem front_ne_target : front ≠ target := by
  intro h
  exact front_ne_zero ((congrArg KanComplex.Path2.simplex h).trans target_zero)

theorem w0 : K.face 2 0 witness.simplex = zero 2 := witness.face0
theorem w1 : K.face 2 1 witness.simplex = zero 2 := witness.face1.trans target_zero
theorem w2 : K.face 2 2 witness.simplex ≠ zero 2 := fun h =>
  front_ne_zero (witness.face2.symm.trans h)
theorem w3 : K.face 2 3 witness.simplex = zero 2 := witness.face3.trans target_zero
/-- The exact front contraction produced by the fixed recipe need not be a degeneracy,
even when the four input paths are identities. -/
theorem witness_nondegenerate (i : Nat) (hi : i ≤ 2) (t : K.Simplex 2) :
    witness.simplex ≠ K.degen 2 i t := by
  intro he
  have ht : t = zero 2 := by
    have hcases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hcases with rfl|rfl|rfl
    · have h := w0
      rw [he, K.face_degen_eq 1 t (i:=0) (by decide)] at h
      exact h
    · have h := w1
      rw [he, K.face_degen_eq 1 t (i:=1) (by decide)] at h
      exact h
    · have h := w3
      rw [he, K.face_degen_succ 1 t (i:=2) (by decide)] at h
      exact h
  apply w2
  rw [he,ht]
  rfl

#print axioms witness_nondegenerate
def zeroHorn : Horn S 2 2 where
  missing_le := by decide
  facet := fun _ _ => zero 2
  compatibility := by
    intro i j hi hj hmi hmj hij
    rfl

def Extends {n j} (L : Horn S n j) (s : Lab (n+1)) : Prop :=
  ∀ (i : Nat) (_hi : i ≤ n+1) (hm : i≠j), S.face n i s = L.facet i hm

theorem nonunique_three_horn :
    ∃ u v : S.Simplex 3, u ≠ v ∧ Extends zeroHorn u ∧ Extends zeroHorn v := by
  refine ⟨witness.simplex, zero 3, witness_nondegenerate 0 (by decide) (zero 2), ?_, ?_⟩
  · intro i hi hm
    have h : i = 0 ∨ i = 1 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl
    · exact w0
    · exact w1
    · exact w3
  · intro i hi hm; rfl

#print axioms nonunique_three_horn

/-- In a chosen Kan complex, the prescribed pentagon front on four identities
need not equal its reflexive target, and the actual recipe that compares them
need not yield any degenerate simplex. -/
theorem exists_nondegenerate_pentagon_front :
    ∃ (X : KanComplex) (x : X.Obj), let p := X.reflPath x
      let b := X.compPath p (X.compPath p p)
      let f := X.pentagonInnerRightFrontPath2 p p p p
      let w := FixedRecipe.frontOfPentagon X p p p p (X.pentagonWitness_native p p p p)
      f ≠ X.reflPath2 b ∧
        ∀ (i : Nat), i ≤ 2 → ∀ t : X.Simplex 2, w.simplex ≠ X.degen 2 i t := by
  exact ⟨K,origin,front_ne_target,witness_nondegenerate⟩

#print axioms exists_nondegenerate_pentagon_front

end HigherLambdaModel.Lambda.ExtensionalKan.BooleanHorn


import NaturalCoherence.CircleCover

/-!
# Winding numbers: `π₁` of the free circle and of `BZ`; `circleCoc` is a weak equivalence

For a simplicial set `B` with an integer cocycle `φ : B ⟶ BZ`:

* `Cover.wind φ f`: the winding number of a loop `f : B.PtSimplex 1 x` (the cocycle on it).
  `wind_eq_of_relStruct`: it is invariant under the homotopy relation, so it descends to
  `windClass φ : HomotopyClasses B 1 x → ℤ`.
* If the cover `P φ` is a contractible Kan complex: `exists_wind` (every integer occurs, at every
  vertex), `nonempty_relStruct_of_wind_eq` (loops with equal winding number are homotopic: the
  homotopy is built in `P φ` and projected), so `windClass_bijective` (`π₁(B, x) ≃ ℤ`) at every
  vertex. `exists_edge`, `subsingleton_π₀`: `B` is connected.
* `push`, `pushRel`, `mapπ₁`: functoriality of `π₁`. `windClass_mapπ₁`: `φ` preserves the winding
  number.
* `windClass_bijective_BZ`: `π₁(BZ, *) ≃ ℤ` directly. `subsingleton_π₀_BZ`.
* `windClass_bijective_circle`: `π₁(U F circle, x) ≃ ℤ` at every vertex.
* **`circleCoc_weakEquiv`**: `circleCoc : U F circle ⟶ BZ` is a bijection on `π₀`, a bijection on
  `π₁` at every vertex, and all higher homotopy classes of both sides vanish at every vertex. This
  is a weak equivalence in the combinatorial (Kan-complex homotopy-group) sense. It is not stated
  with Mathlib's model-category weak equivalences, which do not exist at this pin.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

namespace Cover

variable {B : SSet.{u}} (φ : B ⟶ BZ.{u})

lemma yonedaEquiv_const_edge (x : B _⦋0⦌) :
    yonedaEquiv (const x : Δ[1] ⟶ B) =
      B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := rfl

lemma coc_const_edge (x : B _⦋0⦌) (p q : Fin 2) :
    coc φ (yonedaEquiv (const x : Δ[1] ⟶ B)) p q = 0 := by
  rw [yonedaEquiv_const_edge, coc_map]
  exact coc_self φ x _

/-- The **winding number** of a loop: the value of the cocycle on it. -/
def wind {x : B _⦋0⦌} (f : B.PtSimplex 1 x) : ℤ := coc φ (yonedaEquiv f.map) 0 1

lemma coc_face (h : Δ[2] ⟶ B) (j : Fin 3) (p q : Fin 2) :
    coc φ (yonedaEquiv (stdSimplex.δ j ≫ h)) p q =
      coc φ (yonedaEquiv h) (j.succAbove p) (j.succAbove q) := by
  rw [yonedaEquiv_δ_comp, coc_δ]

/-- The winding number is invariant under the homotopy relation. -/
lemma wind_eq_of_relStruct {x : B _⦋0⦌} {f g : B.PtSimplex 1 x}
    (h : PtSimplex.RelStruct₀ f g) : wind φ f = wind φ g := by
  have e0 : stdSimplex.δ 0 ≫ h.map = f.map := h.δ_castSucc_map
  have e1 : stdSimplex.δ 1 ≫ h.map = g.map := h.δ_succ_map
  have e2 : stdSimplex.δ 2 ≫ h.map = const x := h.δ_map_of_gt 2 (by decide)
  have h0 : wind φ f = coc φ (yonedaEquiv h.map) 1 2 := by
    rw [wind, ← e0, coc_face]; rfl
  have h1 : wind φ g = coc φ (yonedaEquiv h.map) 0 2 := by
    rw [wind, ← e1, coc_face]; rfl
  have h2 : coc φ (yonedaEquiv h.map) 0 1 = 0 := by
    rw [← coc_const_edge φ x 0 1, ← e2, coc_face]; rfl
  have := coc_add φ (yonedaEquiv h.map) 0 1 2
  omega

/-- The winding number on homotopy classes. -/
def windClass {x : B _⦋0⦌} : HomotopyClasses B 1 x → ℤ :=
  Quot.lift (wind φ) (fun _ _ ⟨h⟩ => wind_eq_of_relStruct φ h)

/-- A loop from an edge with both ends at `x`. -/
def ofEdge {x : B _⦋0⦌} (e : Δ[1] ⟶ B) (h0 : stdSimplex.δ 0 ≫ e = const x)
    (h1 : stdSimplex.δ 1 ≫ e = const x) : B.PtSimplex 1 x where
  map := e
  comm := by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundary.ι_ι]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl

section Contractible

variable (hP : IsContractibleKan (P φ))
include hP

/-- **Every integer is a winding number** at every vertex, if the cover is contractible. -/
lemma exists_wind (x : B _⦋0⦌) (n : ℤ) : ∃ f : B.PtSimplex 1 x, wind φ f = n := by
  let F : Fin 2 → (Δ[0] ⟶ P φ) := fun j =>
    yonedaEquiv.symm (if j = 0 then Pmk φ x n else Pmk φ x 0)
  have hF : boundary.IsCompatible F := trivial
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 hP) 1 hF.desc
  have hface : ∀ j, stdSimplex.δ j ≫ σ = F j := fun j => by
    rw [← boundary.ι_ι, Category.assoc, hσ, hF.ι_desc]
  have v0 : (P φ).δ 0 (yonedaEquiv σ) = Pmk φ x n := by
    rw [← yonedaEquiv_δ_comp, hface]; simp [F, SSet.yonedaEquiv_const]
  have v1 : (P φ).δ 1 (yonedaEquiv σ) = Pmk φ x 0 := by
    rw [← yonedaEquiv_δ_comp, hface]; simp [F, SSet.yonedaEquiv_const]
  have hpr : ∀ j, stdSimplex.δ j ≫ σ ≫ pr φ = const x := fun j => by
    rw [← Category.assoc, hface, SSet.yonedaEquiv_symm_comp, ← yonedaEquiv_symm_zero]
    congr 1
    fin_cases j <;> simp
  refine ⟨ofEdge (σ ≫ pr φ) (hpr 0) (hpr 1), ?_⟩
  have s0 := congrArg (fun z => z.2.down) v0
  have s1 := congrArg (fun z => z.2.down) v1
  simp only [P_δ_snd] at s0 s1
  change coc φ (yonedaEquiv σ).1 0 1 = n
  have : (0 : Fin 2).succAbove 0 = 1 := rfl
  have : (1 : Fin 2).succAbove 0 = 0 := rfl
  simp_all [coc_self]

/-- **Loops with the same winding number are homotopic**, if the cover is contractible. -/
lemma nonempty_relStruct_of_wind_eq {x : B _⦋0⦌} {f g : B.PtSimplex 1 x}
    (h : wind φ f = wind φ g) : Nonempty (PtSimplex.RelStruct₀ f g) := by
  let e : Fin 3 → B _⦋1⦌ :=
    ![yonedaEquiv f.map, yonedaEquiv g.map, yonedaEquiv (const x : Δ[1] ⟶ B)]
  have hv : ∀ j (i : Fin 2), B.δ i (e j) = x := by
    intro j i
    fin_cases j
    · change B.δ i (yonedaEquiv f.map) = x
      rw [← yonedaEquiv_δ_comp, PtSimplex.δ_map, SSet.yonedaEquiv_const]
    · change B.δ i (yonedaEquiv g.map) = x
      rw [← yonedaEquiv_δ_comp, PtSimplex.δ_map, SSet.yonedaEquiv_const]
    · change B.δ i (yonedaEquiv (const x : Δ[1] ⟶ B)) = x
      rw [← yonedaEquiv_δ_comp, comp_const, SSet.yonedaEquiv_const]
  let F : Fin 3 → (Δ[1] ⟶ P φ) := fun j => yonedaEquiv.symm (Pmk φ (e j) 0)
  have hF : boundary.IsCompatible F := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    simp only [F, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [P_δ_fst, P_δ_fst, hv, hv]
    apply ULift.ext
    rw [P_δ_snd, P_δ_snd]
    fin_cases j <;> fin_cases k <;> simp only [Fin.lt_def] at hjk <;> (try omega) <;>
      simp [e, coc_self, coc_const_edge]
    exact h
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 hP) 2 hF.desc
  have hface0 : ∀ j, stdSimplex.δ j ≫ σ = F j := fun j => by
    rw [← boundary.ι_ι, Category.assoc, hσ, hF.ι_desc]
  have hface : ∀ j, stdSimplex.δ j ≫ σ ≫ pr φ = yonedaEquiv.symm (e j) := fun j => by
    rw [← Category.assoc, hface0, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨{
    map := σ ≫ pr φ
    δ_castSucc_map := by
      rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hface]
      exact Equiv.symm_apply_apply _ _
    δ_succ_map := by
      rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hface]
      exact Equiv.symm_apply_apply _ _
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by
      obtain rfl : j = 2 := by
        fin_cases j <;> simp_all [Fin.lt_def]
      rw [hface]
      exact Equiv.symm_apply_apply _ _ }⟩

/-- **Any two vertices are joined by an edge**, if the cover is contractible. -/
lemma exists_edge (x y : B _⦋0⦌) : ∃ e : B _⦋1⦌, B.δ 1 e = x ∧ B.δ 0 e = y := by
  let F : Fin 2 → (Δ[0] ⟶ P φ) := fun j =>
    yonedaEquiv.symm (if j = 0 then Pmk φ y 0 else Pmk φ x 0)
  have hF : boundary.IsCompatible F := trivial
  obtain ⟨σ, hσ⟩ := (isContractibleKan_iff_forall_extends.1 hP) 1 hF.desc
  have hface : ∀ j, stdSimplex.δ j ≫ σ = F j := fun j => by
    rw [← boundary.ι_ι, Category.assoc, hσ, hF.ι_desc]
  have v0 : (P φ).δ 0 (yonedaEquiv σ) = Pmk φ y 0 := by
    rw [← yonedaEquiv_δ_comp, hface]; simp [F, SSet.yonedaEquiv_const]
  have v1 : (P φ).δ 1 (yonedaEquiv σ) = Pmk φ x 0 := by
    rw [← yonedaEquiv_δ_comp, hface]; simp [F, SSet.yonedaEquiv_const]
  exact ⟨(yonedaEquiv σ).1, congrArg Prod.fst v1, congrArg Prod.fst v0⟩

/-- `B` is connected, if the cover is contractible. -/
lemma subsingleton_π₀ : Subsingleton (π₀ B) := ⟨fun a b => by
  induction a using π₀.rec with | mk x =>
  induction b using π₀.rec with | mk y =>
  obtain ⟨e, h1, h0⟩ := exists_edge φ hP x y
  exact π₀.sound (Edge.mk e h1 h0)⟩

/-- **The winding number is a bijection** `π₁(B, x) ≃ ℤ` at every vertex, if the cover is
contractible. -/
theorem windClass_bijective (x : B _⦋0⦌) : Function.Bijective (windClass φ (x := x)) := by
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · induction a using Quot.ind with | mk f =>
    induction b using Quot.ind with | mk g =>
    exact Quot.sound (nonempty_relStruct_of_wind_eq φ hP hab)
  · obtain ⟨f, hf⟩ := exists_wind φ hP x n
    exact ⟨Quot.mk _ f, hf⟩

end Contractible

/-! ### Functoriality of `π₁` -/

/-- Push a loop forward. -/
def push {X Y : SSet.{u}} (g : X ⟶ Y) {x : X _⦋0⦌} (f : X.PtSimplex 1 x) :
    Y.PtSimplex 1 (g.app _ x) :=
  ofEdge (f.map ≫ g) (by rw [← Category.assoc, PtSimplex.δ_map, const_comp])
    (by rw [← Category.assoc, PtSimplex.δ_map, const_comp])

/-- Push a homotopy forward. -/
def pushRel {X Y : SSet.{u}} (g : X ⟶ Y) {x : X _⦋0⦌} {f f' : X.PtSimplex 1 x}
    (h : PtSimplex.RelStruct₀ f f') : PtSimplex.RelStruct₀ (push g f) (push g f') where
  map := h.map ≫ g
  δ_castSucc_map := by rw [← Category.assoc, h.δ_castSucc_map]; rfl
  δ_succ_map := by rw [← Category.assoc, h.δ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [← Category.assoc, h.δ_map_of_lt j hj, const_comp]
  δ_map_of_gt j hj := by rw [← Category.assoc, h.δ_map_of_gt j hj, const_comp]

/-- The map on `π₁` induced by a map of simplicial sets. -/
def mapπ₁ {X Y : SSet.{u}} (g : X ⟶ Y) {x : X _⦋0⦌} :
    HomotopyClasses X 1 x → HomotopyClasses Y 1 (g.app _ x) :=
  Quot.map (push g) (fun _ _ ⟨h⟩ => ⟨pushRel g h⟩)

lemma windClass_mapπ₁ {x : B _⦋0⦌} (a : HomotopyClasses B 1 x) :
    windClass (𝟙 BZ.{u}) (mapπ₁ φ a) = windClass φ a := by
  induction a using Quot.ind
  rfl

end Cover

/-! ### `π₀` and `π₁` of `BZ` -/

open Cover Cocycle

instance : Subsingleton (BZ.{u} _⦋0⦌) :=
  ⟨fun a b => BZ.ext' (fun p q => by
    fin_cases p; fin_cases q
    exact (C.diag _ 0).trans (C.diag _ 0).symm)⟩

lemma BZ_edge_ext {e e' : BZ.{u} _⦋1⦌} (h : (BZ.val e).1 0 1 = (BZ.val e').1 0 1) : e = e' := by
  apply BZ.ext'
  have key : ∀ a : BZ.{u} _⦋1⦌, ∀ p q : Fin 2,
      (BZ.val a).1 p q = (q.val - p.val : ℤ) * (BZ.val a).1 0 1 := by
    intro a p q
    have d0 := C.diag (BZ.val a) 0
    have d1 := C.diag (BZ.val a) 1
    have c := (BZ.val a).2 0 1 0
    fin_cases p <;> fin_cases q <;> simp <;> omega
  intro p q
  rw [key e, key e', h]

lemma subsingleton_π₀_BZ : Subsingleton (π₀ BZ.{u}) := ⟨fun a b => by
  induction a using π₀.rec with | mk x =>
  induction b using π₀.rec with | mk y =>
  rw [Subsingleton.elim x y]⟩

/-- **`π₁ BZ ≃ ℤ`**: the winding number is a bijection at the (unique) vertex. -/
theorem windClass_bijective_BZ (x : BZ.{u} _⦋0⦌) :
    Function.Bijective (windClass (𝟙 BZ.{u}) (x := x)) := by
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · induction a using Quot.ind with | mk f =>
    induction b using Quot.ind with | mk g =>
    have hfg : f = g := by
      have : f.map = g.map := yonedaEquiv.injective (BZ_edge_ext hab)
      cases f; cases g; cases this; rfl
    subst hfg
    exact Quot.sound ⟨PtSimplex.RelStruct.refl f 0⟩
  · let e : BZ.{u} _⦋1⦌ := BZ.mk ⟨fun i j => (j.val - i.val : ℤ) * n, fun i j l => by
      simp only; rw [← add_mul]; congr 1; omega⟩
    have hv : ∀ i, stdSimplex.δ i ≫ (yonedaEquiv.symm e) = (const x : Δ[0] ⟶ BZ.{u}) :=
      fun i => yonedaEquiv.injective (Subsingleton.elim _ _)
    refine ⟨Quot.mk _ (ofEdge (yonedaEquiv.symm e) (hv 0) (hv 1)), ?_⟩
    change (BZ.val (yonedaEquiv (yonedaEquiv.symm e))).1 0 1 = n
    rw [Equiv.apply_symm_apply]
    simp [e, BZ.val, BZ.mk]

/-! ### `circleCoc : U F circle ⟶ BZ` is a weak equivalence (combinatorially) -/

/-- **`π₁` of the free circle is `ℤ`** at every vertex, via the winding number. -/
theorem windClass_bijective_circle (x : (free circle.{u}).X _⦋0⦌) :
    Function.Bijective (windClass circleCoc.{u} (x := x)) :=
  windClass_bijective _ isContractibleKan_circleCover x

/-- **`circleCoc` is a weak equivalence**, in the combinatorial sense: it is a bijection on `π₀`
(both sides are connected and nonempty), a bijection on `π₁` at every vertex, and all higher
homotopy classes of both sides are trivial at every vertex. -/
theorem circleCoc_weakEquiv :
    Function.Bijective (mapπ₀ circleCoc.{u}) ∧
      (∀ x : (free circle.{u}).X _⦋0⦌, Function.Bijective (mapπ₁ circleCoc.{u} (x := x))) ∧
      (∀ (k : ℕ) (x : (free circle.{u}).X _⦋0⦌),
        Subsingleton (HomotopyClasses (free circle.{u}).X (k + 2) x)) ∧
      (∀ (k : ℕ) (y : BZ.{u} _⦋0⦌), Subsingleton (HomotopyClasses BZ.{u} (k + 2) y)) := by
  have hc := subsingleton_π₀ _ isContractibleKan_circleCover
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ?_⟩, fun x => ?_, fun k x => ?_,
    fun k y => subsingleton_homotopyClasses_BZ k y⟩
  · have := subsingleton_π₀_BZ.{u}
    let v : (free circle.{u}).X _⦋0⦌ := (unit circle.{u}).app _ (yonedaEquiv circle.base)
    exact ⟨π₀.mk v, Subsingleton.elim _ _⟩
  · have h1 := windClass_bijective_circle x
    have h2 := windClass_bijective_BZ.{u} (circleCoc.{u}.app _ x)
    have hcomp : windClass (𝟙 BZ.{u}) ∘ mapπ₁ circleCoc.{u} (x := x) = windClass circleCoc :=
      funext (windClass_mapπ₁ circleCoc)
    rw [← hcomp] at h1
    exact (Function.Bijective.of_comp_iff' h2 _).1 h1
  · have := (free circle.{u}).kanComplex
    exact forall_extends_iff_subsingleton.1 (fun b => circle_extends (k := k) b) x

end NaturalCoherence

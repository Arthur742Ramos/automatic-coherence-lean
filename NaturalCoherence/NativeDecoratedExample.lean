import NaturalCoherence.NativeDecorated
import AutomaticCoherence.NativeSingularKan

/-!
# A native chosen filler that depends on an extra face argument

The native horn interface lets a chosen filler read the unconstrained facets at indices
`≥ n + 2`. This file shows that this freedom is real, so a free construction for native
choices must attach one filler for every decorated horn (ordinary horn **and** extras), not one
per ordinary horn.

* `twist F E`: starting from any native filler data `F` and a choice of edges `E` with prescribed
  endpoints, refill the `1`-dimensional horns by the edge whose *missing* vertex is the extra
  facet at index `2`. All other horns keep the fillers of `F`.
* `twist_face_missing`: for `H : Horn S 0 0`, the missing face of the chosen filler is the extra
  facet `H.facet 2`.
* `twist_fill_ne`: two horns with the same relevant facets but different extras get different
  chosen fillers.
* Concrete instance: the native singular Kan complex of an indiscrete two-point space
  (`Indisc`), where any two vertices are joined by an edge. `indisc_fill_depends_on_extra`
  exhibits two native horns with equal in-range facets and different chosen fillers, and
  `indisc_decorated_fill_depends_on_extra` shows the same for the corresponding decorated
  filler on the ordinary simplicial set (same ordinary horn, different extras).
-/

open CategoryTheory Simplicial SSet SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan

namespace NaturalCoherence

namespace NativeDecorated

variable {S : SimplicialSet}

/-- Edges with prescribed endpoints: `edge a b` goes from `a` (face `1`) to `b` (face `0`). -/
structure EdgeData (S : SimplicialSet) where
  edge : S.Simplex 0 → S.Simplex 0 → S.Simplex 1
  face_one : ∀ a b, S.face 0 1 (edge a b) = a
  face_zero : ∀ a b, S.face 0 0 (edge a b) = b

/-- The `1`-dimensional chosen fillers of `twist`: the missing vertex is the extra facet `2`. -/
def twistFillZero (E : EdgeData S) {m : ℕ} (H : Horn S 0 m) : S.Simplex 1 :=
  if hm : m = 0 then
    E.edge (H.facet 1 (by omega)) (H.facet 2 (by have := H.missing_le; omega))
  else
    E.edge (H.facet 2 (by have := H.missing_le; omega)) (H.facet 0 (by omega))

/-- Refill the `1`-dimensional horns of `F` using the extra facet `2`. -/
def twist (F : NativeFill S) (E : EdgeData S) : NativeFill S where
  fill {n m} H :=
    match n, H with
    | 0, H => twistFillZero E H
    | _ + 1, H => F.fill H
  fill_spec {n m} H i hi hne := by
    match n, H with
    | 0, H =>
      change S.face 0 i (twistFillZero E H) = _
      unfold twistFillZero
      have := H.missing_le
      split_ifs with hm
      · obtain rfl : i = 1 := by omega
        exact E.face_one _ _
      · obtain rfl : i = 0 := by omega
        exact E.face_zero _ _
    | _ + 1, H => exact F.fill_spec H hi hne

/-- The chosen filler of a `1`-horn missing `0` is the edge from its facet `1` to its extra
facet `2`. -/
lemma twist_fill_zero_zero (F : NativeFill S) (E : EdgeData S) (H : Horn S 0 0) :
    (twist F E).fill H = E.edge (H.facet 1 (by omega)) (H.facet 2 (by omega)) := by
  change twistFillZero E H = _
  unfold twistFillZero
  rw [dite_eq_left rfl]

/-- **The missing face of the chosen filler is the extra facet.** -/
lemma twist_face_missing (F : NativeFill S) (E : EdgeData S) (H : Horn S 0 0) :
    S.face 0 0 ((twist F E).fill H) = H.facet 2 (by omega) := by
  rw [twist_fill_zero_zero, E.face_zero]

/-- Higher-dimensional horns keep their fillers. -/
lemma twist_fill_succ (F : NativeFill S) (E : EdgeData S) {d m : ℕ} (H : Horn S (d + 1) m) :
    (twist F E).fill H = F.fill H := rfl

/-- The `1`-horn missing `0` with in-range facet `a` and extra facets `b`. -/
def hornAB (a b : S.Simplex 0) : Horn S 0 0 where
  missing_le := by omega
  facet i _ := if i = 1 then a else b
  compatibility := trivial

/-- **The chosen filler depends on an extra.** Two horns with the same in-range facets and
different extra facets `2` have different chosen fillers in `twist F E`. -/
theorem twist_fill_ne (F : NativeFill S) (E : EdgeData S) {a b b' : S.Simplex 0} (hb : b ≠ b') :
    (∀ (i : ℕ) (_ : i ≤ 1) (hi : i ≠ 0), (hornAB a b).facet i hi = (hornAB a b').facet i hi) ∧
      (twist F E).fill (hornAB a b) ≠ (twist F E).fill (hornAB a b') := by
  refine ⟨fun i hi hi0 => ?_, fun h => hb ?_⟩
  · obtain rfl : i = 1 := by omega
    simp [hornAB]
  · have := congrArg (S.face 0 0) h
    rwa [twist_face_missing, twist_face_missing] at this

/-! ### A concrete native Kan complex -/

/-- A two-point type with the indiscrete topology. -/
def Indisc : Type := Bool

instance : TopologicalSpace Indisc := ⊤

/-- Every function into `Indisc` is continuous. -/
lemma continuous_indisc {α : Type} [TopologicalSpace α] (f : α → Indisc) : Continuous f :=
  continuous_top

/-- In the indiscrete space any two points are joined by an edge. -/
noncomputable def indiscEdge (a b : C((mk 0).toTopObj, Indisc)) : C((mk 1).toTopObj, Indisc) :=
  ⟨fun t => if (t : ToType ⦋1⦌ → NNReal) 1 = 0 then a default else b default,
    continuous_indisc _⟩

lemma toTopMap_δ_one_one (p : (mk 0).toTopObj) :
    (toTopMap (δ (1 : Fin 2)) p : ToType ⦋1⦌ → NNReal) 1 = 0 := by
  rw [coe_toTopMap]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exfalso
  revert hj
  decide +revert

lemma toTopMap_δ_zero_one (p : (mk 0).toTopObj) :
    (toTopMap (δ (0 : Fin 2)) p : ToType ⦋1⦌ → NNReal) 1 = 1 := by
  rw [coe_toTopMap]
  have : Finset.univ.filter (fun j : ToType ⦋0⦌ => (δ (0 : Fin 2)) j = 1) = Finset.univ := by
    decide
  rw [this]
  exact p.2

/-- The edge data of the indiscrete space. -/
noncomputable def indiscEdgeData : EdgeData (nativeSingularSimplicial Indisc) where
  edge := indiscEdge
  face_one a b := by
    apply ContinuousMap.ext
    intro p
    refine (nativeSingular_face_apply Indisc 0 1 (indiscEdge a b) p).trans ?_
    change (if _ then _ else _) = _
    rw [ite_eq_left (toTopMap_δ_one_one p), Subsingleton.elim (default : (mk 0).toTopObj) p]
  face_zero a b := by
    apply ContinuousMap.ext
    intro p
    refine (nativeSingular_face_apply Indisc 0 0 (indiscEdge a b) p).trans ?_
    change (if _ then _ else _) = _
    rw [ite_eq_right (by rw [toTopMap_δ_zero_one]; exact one_ne_zero),
      Subsingleton.elim (default : (mk 0).toTopObj) p]

/-- The native Kan complex of the indiscrete space with the twisted, extra-dependent fillers. -/
noncomputable def indiscTwisted : KanComplex :=
  (twist (nativeSingularKan Indisc).nativeFill indiscEdgeData).kan

/-- The two constant vertices. -/
def indiscVertex (x : Bool) : (nativeSingularSimplicial Indisc).Simplex 0 :=
  ContinuousMap.const _ (show Indisc from x)

lemma indiscVertex_ne : indiscVertex true ≠ indiscVertex false := by
  intro h
  have := congrArg (fun f : C((mk 0).toTopObj, Indisc) => f default) h
  exact Bool.noConfusion this

/-- **Test: a native chosen filler depending on an extra.** In `indiscTwisted`, two native
`1`-horns with the same in-range facet and different extra facets `2` have different chosen
fillers. -/
theorem indisc_fill_depends_on_extra :
    ∃ H H' : Horn indiscTwisted.toSimplicialSet 0 0,
      (∀ (i : ℕ) (_ : i ≤ 1) (hi : i ≠ 0), H.facet i hi = H'.facet i hi) ∧
        indiscTwisted.fill H ≠ indiscTwisted.fill H' :=
  ⟨hornAB (indiscVertex true) (indiscVertex true), hornAB (indiscVertex true) (indiscVertex false),
    twist_fill_ne (nativeSingularKan Indisc).nativeFill indiscEdgeData (a := indiscVertex true)
      indiscVertex_ne⟩

/-- **Test, decorated side.** The decorated chosen filler corresponding to `indiscTwisted`
(through the strict data bridge `fillEquiv`) takes different values on the *same* ordinary
horn with different extras. -/
theorem indisc_decorated_fill_depends_on_extra :
    ∃ (h : (Λ[1, 0] : SSet.{0}) ⟶ indiscTwisted.toSimplicialSet.ordinary)
      (e e' : ℕ → indiscTwisted.toSimplicialSet.ordinary _⦋0⦌),
      (fillEquiv _ indiscTwisted.nativeFill).fill h e ≠
        (fillEquiv _ indiscTwisted.nativeFill).fill h e' := by
  let S := indiscTwisted.toSimplicialSet
  let H := hornAB (S := S) (indiscVertex false) (indiscVertex true)
  let H' := hornAB (S := S) (indiscVertex false) (indiscVertex false)
  have hrel : toOrd (k := 0) H = toOrd (k := 0) H' := by
    apply SSet.horn.hom_ext
    intro j hj
    rw [toOrd_app_face, toOrd_app_face]
    congr 1
    have : j = 1 := by fin_cases j <;> simp_all
    subst this
    rfl
  refine ⟨toOrd (k := 0) H, fun j => (S.ordinaryDegree 0).symm (extrasOf (k := 0) H j),
    fun j => (S.ordinaryDegree 0).symm (extrasOf (k := 0) H' j), fun heq => ?_⟩
  change indiscTwisted.nativeFill.toDecorated.fill _ _ =
    indiscTwisted.nativeFill.toDecorated.fill _ _ at heq
  conv_rhs at heq => rw [hrel]
  rw [NativeFill.toDecorated_fill_toOrd, NativeFill.toDecorated_fill_toOrd] at heq
  exact (twist_fill_ne (nativeSingularKan Indisc).nativeFill indiscEdgeData
    (a := indiscVertex false) indiscVertex_ne).2 (toSimplexMap_injective heq)

end NativeDecorated

end NaturalCoherence

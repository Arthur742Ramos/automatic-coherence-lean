import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Gluing maps out of `∂Δ[n + 1]`

Mathlib (at the pinned revision) expresses horns as multicoequalizers of their faces and provides
`horn.IsCompatible.desc`, but gives no analogous gluing for the boundary `∂Δ[n + 1]`. This file
adds it, following the horn construction in `Mathlib/AlgebraicTopology/SimplicialSet/HornColimits`.

* `NaturalCoherence.boundary.multicoequalizerDiagram`: `∂Δ[n]` is the multicoequalizer of its
  codimension-one faces along the codimension-two faces.
* `NaturalCoherence.boundary.IsCompatible f`: the faces `f j : Δ[n] ⟶ X` (`j : Fin (n + 2)`)
  agree on the codimension-two faces.
* `NaturalCoherence.boundary.IsCompatible.desc`, `ι_desc`: the glued map `∂Δ[n + 1] ⟶ X` whose
  `j`-th face is `f j`.
-/

universe u

open CategoryTheory Opposite Limits Simplicial SSet

namespace NaturalCoherence

namespace boundary

variable {n : ℕ}

/-- The multicoequalizer diagram which expresses `∂Δ[n]` as a gluing of all codimension-one
faces of the standard simplex along the codimension-two faces. -/
lemma multicoequalizerDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (boundary.{u} n)
      (ι := Fin (n + 1)) (fun j ↦ stdSimplex.face {j}ᶜ)
      (fun j k ↦ stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

/-- The boundary is a multicoequalizer of its codimension-one faces. -/
noncomputable def isColimit (n : ℕ) :
    IsColimit ((multicoequalizerDiagram.{u} n).multicofork.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  (multicoequalizerDiagram n).isColimit'

variable {X : SSet.{u}}

/-- The condition that a family of maps `Δ[n] ⟶ X`, `j : Fin (n + 2)`, are the faces of a map
`∂Δ[n + 1] ⟶ X`. -/
protected def IsCompatible (f : ∀ (_ : Fin (n + 2)), (Δ[n] : SSet.{u}) ⟶ X) : Prop :=
  match n with
  | 0 => True
  | n + 1 => ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k

@[simp]
lemma isCompatible_zero_iff_true (f : ∀ (_ : Fin 2), (Δ[0] : SSet.{u}) ⟶ X) :
    boundary.IsCompatible f ↔ True := Iff.rfl

lemma isCompatible_iff (f : ∀ (_ : Fin (n + 3)), (Δ[n + 1] : SSet.{u}) ⟶ X) :
    boundary.IsCompatible f ↔
      ∀ (j k : Fin (n + 3)) (hjk : j < k),
        stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k := Iff.rfl

namespace IsCompatible

variable {f : ∀ (_ : Fin (n + 2)), (Δ[n] : SSet.{u}) ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
open stdSimplex in
/-- Auxiliary definition for `boundary.IsCompatible.desc`. -/
private noncomputable def multicofork (hf : boundary.IsCompatible f) :
    Multicofork ((multicoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
      (Subcomplex.toSSetFunctor)) :=
  Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
    obtain _ | n := n
    · rintro ⟨⟨a, b⟩, hab⟩
      change a < b at hab
      ext m ⟨x, hx⟩
      exfalso
      have hx' := hx (Finset.mem_image_of_mem _ (Finset.mem_univ
        (⟨0, Nat.succ_pos _⟩ : Fin (m.unop.len + 1))))
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hx'
      omega
    · rintro ⟨⟨a, b⟩, hab : a < b⟩
      dsimp
      rw [homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
        homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
        hf a b hab])

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_desc (hf : boundary.IsCompatible f) :
    ∃ (φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X), ∀ (j : Fin (n + 2)), SSet.boundary.ι j ≫ φ = f j :=
  ⟨(isColimit.{u} (n + 1)).desc hf.multicofork, fun j ↦ by
    rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
    simpa using! (isColimit.{u} (n + 1)).fac hf.multicofork (.right j)⟩

/-- The map `∂Δ[n + 1] ⟶ X` glued from a compatible family of faces. -/
noncomputable def desc (hf : boundary.IsCompatible f) : (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
  hf.exists_desc.choose

@[reassoc (attr := simp)]
lemma ι_desc (hf : boundary.IsCompatible f) (j : Fin (n + 2)) :
    SSet.boundary.ι j ≫ hf.desc = f j :=
  hf.exists_desc.choose_spec j

end IsCompatible

/-- The faces of a map out of `∂Δ[n + 1]` are compatible. -/
lemma isCompatible_of_hom (g : (∂Δ[n + 1] : SSet.{u}) ⟶ X) :
    boundary.IsCompatible (fun j ↦ SSet.boundary.ι j ≫ g) := by
  obtain _ | n := n
  · trivial
  · intro j k hjk
    simp only [← Category.assoc]
    congr 1
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, SSet.boundary.ι_ι,
      SSet.boundary.ι_ι]
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    simp only [Fin.pred_succ, Fin.castPred_castSucc]
    exact (stdSimplex.δ_comp_δ (by simpa using hjk)).symm

end boundary

end NaturalCoherence

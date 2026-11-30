module

public import Mathlib
public import AutomaticCoherence.NativeSubdivisionCylinderRelabel

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.NativeSubdivisionCylinder
universe u
variable {P Q : Type} [LinearOrder P] [LinearOrder Q]

theorem relabel_simplex_inj (f : P ↪o Q) (a : SimplexCategoryᵒᵖ) :
    Function.Injective ((orderedNerveMap.{u} (relabelVertex f)).app a) := by
  intro p q e
  apply ULift.ext
  apply OrderHom.ext
  funext i
  apply relabel_inj f
  exact congrFun (congrArg (fun x : (orderedNerve.{u} (Vertex Q)).obj a =>
    (x.down : Fin (a.unop.len+1) → Vertex Q)) e) i

theorem existsLiteralPullback (f : P ↪o Q) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex Q)).obj a)
    (within : ∀ x∈support p, x∈Set.range f) :
    ∃ q : (orderedNerve.{u} (Vertex P)).obj a, (orderedNerveMap (relabelVertex f)).app a q=p := by
  have lift (i : Fin (a.unop.len+1)) : ∃ q, relabelVertex f q=p.down i :=
    relabelVert_exists f _ (fun x hx => within x ((mem_support p x).mpr ⟨i,hx⟩))
  let q (i : Fin (a.unop.len+1)) := (lift i).choose
  have eq i : relabelVertex f (q i)=p.down i := (lift i).choose_spec
  refine ⟨ULift.up ⟨q,fun i j hij => (relabel_order_iff f).mp (by rw [eq,eq]; exact p.down.monotone hij)⟩,?_⟩
  apply ULift.ext
  apply OrderHom.ext
  funext i
  exact eq i

noncomputable def literalPullback (f : P ↪o Q) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex Q)).obj a)
    (within : ∀ x∈support p, x∈Set.range f) : (orderedNerve.{u} (Vertex P)).obj a :=
  (existsLiteralPullback f p within).choose

theorem literalPullback_right (f : P ↪o Q) {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex Q)).obj a) (within : ∀ x∈support p, x∈Set.range f) :
    (orderedNerveMap (relabelVertex f)).app a (literalPullback f p within)=p :=
  (existsLiteralPullback f p within).choose_spec

theorem literalPullback_natural (f : P ↪o Q) {a b : SimplexCategoryᵒᵖ} (e : a⟶b)
    (p : (orderedNerve.{u} (Vertex Q)).obj a) (within : ∀ x∈support p, x∈Set.range f) :
    (orderedNerve (Vertex P)).map e (literalPullback f p within) =
      literalPullback f ((orderedNerve (Vertex Q)).map e p)
        (fun x hx => within x (support_precompose e p hx)) := by
  apply relabel_simplex_inj f b
  have h := ConcreteCategory.congr_hom ((orderedNerveMap.{u} (relabelVertex f)).naturality e)
    (literalPullback f p within)
  change _ = (orderedNerve (Vertex Q)).map e
    ((orderedNerveMap (relabelVertex f)).app a (literalPullback f p within)) at h
  rw [literalPullback_right] at h ⊢
  exact h

end SSet.NativeSubdivisionCylinder

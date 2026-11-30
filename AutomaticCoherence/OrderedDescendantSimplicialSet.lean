module

public import AutomaticCoherence.SubdivisionControlledOccurrences
public import Mathlib

@[expose] public section

open CategoryTheory Opposite
namespace SSet
universe u
open SimplexCategory
open HigherLambdaModel.Lambda.ExtensionalKan.BarycentricSubdivision

theorem label_finite (n k : Nat) : Finite (Label (Fin (n+1)) k) := by
  induction k with
  | zero => change Finite (Fin (n+1)); infer_instance
  | succ k ih =>
    change Finite (Finset (Label (Fin (n+1)) k))
    classical
    letI : Fintype (Label (Fin (n+1)) k) := Fintype.ofFinite _
    infer_instance

instance (n k : Nat) : Finite (ActiveVertex n k) := by
  unfold ActiveVertex
  letI := label_finite n k
  infer_instance

/-- Source vertices are sorted once globally by target dimension, with
one fixed injective tie-break for coincident tags. This is an ordering
of the source complex, not a separately chosen orientation per cell. -/
noncomputable def descendantTagVertexOrder {X : SSet.{u}} {n k : Nat}
    (tag : ActiveVertex n k → RegularFlagFace X) : LinearOrder (ActiveVertex n k) := by
  classical
  letI : Fintype (ActiveVertex n k) := Fintype.ofFinite _
  let e := Fintype.equivFin (ActiveVertex n k)
  let rank : ActiveVertex n k → Lex (Nat × Fin (Fintype.card (ActiveVertex n k))) :=
    fun x => toLex ((tag x).val.dimension,e x)
  refine LinearOrder.lift' rank (fun x y h => e.injective (congrArg (fun z => (ofLex z).2) h))

theorem descendantTagVertexOrder_rank_mono {X : SSet.{u}} {n k : Nat}
    (tag : ActiveVertex n k → RegularFlagFace X) :
    @Monotone (ActiveVertex n k) Nat (descendantTagVertexOrder tag).toPreorder _
      (fun v => (tag v).val.dimension) := by
  classical
  intro a b h
  exact (Prod.Lex.toLex_le_toLex'.mp h).1

/-- The ordered simplicial set of one actual finite barycentric source
grid. All literal faces of descendants are included, and repeated
vertices of a simplex encode degeneracy in the usual way. -/

def orderedDescendantSSet (n k : Nat) (ordering : LinearOrder (ActiveVertex n (k+1))) : SSet.{u} := by
  letI := ordering
  exact {
    obj := fun a => ULift.{u} {f : Fin (a.unop.len+1) →o ActiveVertex n (k+1) //
      ∃ t : Finset (Label (Fin (n+1)) (k+1)), Descendant Finset.univ (k+1) t ∧
        ∀ i, (f i).val∈t}
    map := fun g => ↾fun f => ULift.up ⟨f.down.val.comp g.unop.toOrderHom,by
      obtain ⟨t,h,hf⟩ := f.down.property
      exact ⟨t,h,fun i => hf (g.unop.toOrderHom i)⟩⟩
    map_id := by intro a; ext f; rfl
    map_comp := by intro a b c f g; ext F; rfl }

/-- The geometrically globally chosen tags extend to an actual
simplicial map on the ordered grid, preserving every original
direction under face and degeneracy restrictions. -/
noncomputable def descendantTagSimplicialMap {X : SSet.{u}} {n k : Nat}
    (tag : ActiveVertex n (k+1) → RegularFlagFace X)
    (compatible : ∀ (t : Finset (Label (Fin (n+1)) (k+1))),
      Descendant Finset.univ (k+1) t →
      ∀ (v w : ActiveVertex n (k+1)), v.val∈t → w.val∈t → tag v ≤ tag w ∨ tag w ≤ tag v) :
    orderedDescendantSSet.{u} n k (descendantTagVertexOrder tag) ⟶ RegularSecondFlagNerve X := by
  let ordering := descendantTagVertexOrder tag
  letI := ordering
  let Y := orderedDescendantSSet.{u} n k ordering
  have T {a : SimplexCategoryᵒᵖ} (f : Y.obj a) : Monotone (fun i => tag (f.down.val i)) := by
    obtain ⟨t,ht,h⟩ := f.down.property
    intro i j ij
    have bene := compatible t ht (f.down.val i) (f.down.val j) (h i) (h j)
    rcases bene with e|e
    · exact e
    · have E := (descendantTagVertexOrder_rank_mono tag) (f.down.val.monotone ij)
      rcases lt_or_eq_of_le e with h|h
      · exact False.elim ((not_lt_of_ge E) (RegularFlagFace.strict_dimension X h))
      · exact h.ge
  refine { app := fun a => ↾fun f => (T f).functor, naturality := ?_ }
  intro a b f
  ext F : 3
  let L : ComposableArrows (RegularFlagFace X) b.unop.len :=
    (T (Y.map f F)).functor
  let R : ComposableArrows (RegularFlagFace X) b.unop.len :=
    (RegularSecondFlagNerve X).map f ((T F).functor)
  change L=R
  have eq (i : Fin (b.unop.len+1)) : L.obj i=R.obj i := rfl
  let e : L ≅ R := NatIso.ofComponents (fun i => eqToIso (eq i)) (fun _ => Subsingleton.elim _ _)
  exact Functor.ext_of_iso e eq

end SSet

module

public import Mathlib
public import AutomaticCoherence.MonicFlagBarycentricRealization

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

def MonicCarrier.dimension {X : SSet.{u}} (a : MonicCarrier X) : Nat :=
  a.occurrence.unop.1.unop.len

theorem MonicCarrier.dimension_le {X : SSet.{u}} {a b : MonicCarrier X} (f : a ⟶ b) :
    a.dimension≤b.dimension := by
  letI := f.property
  exact len_le_of_mono (carrierOrdinalMap f.val)

private theorem ordinal_mono_eqToHom {a b : SimplexCategory} (f : a ⟶ b) [Mono f]
    (h : a=b) : f=eqToHom h := by
  subst b
  induction a using SimplexCategory.rec
  simpa only [eqToHom_refl] using SimplexCategory.eq_id_of_mono f

/-- No nontrivial arrow at constant dimension: the literal ordinal map
has to be the transported identity, and the simplex label must agree. -/
theorem MonicCarrier.arrow_eqToHom_of_dim_eq {X : SSet.{u}} {a b : MonicCarrier X}
    (f : a ⟶ b) (dim : a.dimension=b.dimension) :
    ∃ e : a=b, f=eqToHom e := by
  let a' := a.occurrence.unop
  let b' := b.occurrence.unop
  letI : Mono (carrierOrdinalMap f.val) := f.property
  have h : a'.1.unop=b'.1.unop := SimplexCategory.ext dim
  have h' : b'.1=a'.1 := congrArg op h.symm
  have F : carrierOrdinalMap f.val=eqToHom h := ordinal_mono_eqToHom _ h
  have ord : f.val.unop.hom = eqToHom h' := by
    have E := congrArg Quiver.Hom.op F
    change f.val.unop.hom = (eqToHom h).op at E
    exact E.trans (by
      have e := CategoryTheory.eqToHom_op h
      exact e)
  have lab : X.map (eqToHom h') b'.2=a'.2 := ord ▸ f.val.unop.map_val
  have e : a=b :=
    congrArg MonicCarrier.mk (congrArg op (Functor.Elements.ext b' a' h' lab).symm)
  subst b
  refine ⟨rfl,?_⟩
  apply Subtype.ext
  apply Quiver.Hom.unop_inj
  apply Functor.Elements.hom_ext
  change f.val.unop.hom = 𝟙 a'.1
  exact ord.trans (congrArg eqToHom (Subsingleton.elim h' rfl))

private def collapseAdjacent {n : Nat} (i : Fin (n+1)) : mk (n+1) ⟶ mk (n+1) :=
  SimplexCategory.σ i ≫ SimplexCategory.δ i.succ

private theorem collapseAdjacent_eq {n : Nat} (i : Fin (n+1)) (j : Fin (n+2)) :
    (collapseAdjacent i).toOrderHom j = if j=i.succ then i.castSucc else j := by
  change i.succ.succAbove (i.predAbove j) = _
  by_cases h : j=i.succ
  · subst j
    rw [Fin.predAbove_succ_self,if_pos rfl]
    exact Fin.succAbove_of_castSucc_lt _ _ i.castSucc_lt_succ
  · rw [Fin.succ_succAbove_predAbove h,if_neg h]

private theorem flags_collapse_when_equal_dimension {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) (n+1)) (i : Fin (n+1))
    (h : (F.obj i.castSucc).dimension=(F.obj i.succ).dimension) :
    (SimplexCategory.toCat.map (collapseAdjacent i)).toFunctor ⋙ F = F := by
  let R := (SimplexCategory.toCat.map (collapseAdjacent i)).toFunctor
  let G := R ⋙ F
  have Rapp (j : Fin (n+2)) : R.obj j = if j=i.succ then i.castSucc else j :=
    collapseAdjacent_eq i j
  have leJ (j : Fin (n+2)) : LE.le (α := Fin (n+2)) (R.obj j) j := by
    rw [Rapp]
    split
    · rename_i e
      exact e ▸ i.castSucc_le_succ
    · exact le_rfl
  let move (j : Fin (n+2)) : G.obj j ⟶ F.obj j := F.map (homOfLE (leJ j))
  have dims (j : Fin (n+2)) : (G.obj j).dimension = (F.obj j).dimension := by
    change (F.obj (R.obj j)).dimension=_
    rw [Rapp]
    split
    · rename_i e
      exact e ▸ h
    · rfl
  have obj (j : Fin (n+2)) : ∃ e : G.obj j=F.obj j, move j=eqToHom e :=
    MonicCarrier.arrow_eqToHom_of_dim_eq (move j) (dims j)
  let eqObj (j : Fin (n+2)) := (obj j).choose
  have homEq (j : Fin (n+2)) : move j=eqToHom (eqObj j) := (obj j).choose_spec
  have nat (a b : Fin (n+2)) (f : a ⟶ b) :
      G.map f ≫ move b = move a ≫ F.map f := by
    change F.map (R.map f) ≫ F.map (homOfLE (leJ b)) =
      F.map (homOfLE (leJ a)) ≫ F.map f
    erw [←Functor.map_comp,←Functor.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  let E : G ≅ F := NatIso.ofComponents (fun j => eqToIso (eqObj j)) (by
    intro a b f
    change G.map f ≫ eqToHom (eqObj b)=eqToHom (eqObj a) ≫ F.map f
    erw [←homEq,←homEq]
    exact nat a b f)
  exact Functor.ext_of_iso E eqObj

/-- Nondegenerate monic flags strictly increase carrier dimension.
Parallel face incidences can still give distinct flags with the same
vertex list, so this is not yet an abstract simplicial complex claim. -/
theorem nondegenerate_monicFlag_dimensions_strict (X : SSet.{u}) {n : Nat}
    (F : (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n) :
    StrictMono (fun i : Fin (n+1) => (F.val.obj i).dimension) := by
  cases n with
  | zero =>
    intro i j h
    omega
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have l := MonicCarrier.dimension_le (F.val.map (homOfLE i.castSucc_le_succ))
    apply lt_of_le_of_ne l
    intro e
    have nd := F.property
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate,SSet.degenerate_eq_iUnion_range_σ] at nd
    apply nd
    apply Set.mem_iUnion.mpr
    refine ⟨i,(CategoryTheory.nerve (MonicCarrier X)).δ i.succ F.val,?_⟩
    exact flags_collapse_when_equal_dimension F.val i e

theorem nondegenerate_monicFlag_distinct_vertices (X : SSet.{u}) {n : Nat}
    (F : (CategoryTheory.nerve (MonicCarrier X)).nonDegenerate n) :
    Function.Injective F.val.obj := by
  intro i j e
  exact (nondegenerate_monicFlag_dimensions_strict X F).injective (congrArg MonicCarrier.dimension e)

end SSet

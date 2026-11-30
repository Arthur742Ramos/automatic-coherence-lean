module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.SecondFlagChartGeometry
public import AutomaticCoherence.RealizationCompactCellSupport

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- The full positive original fat carrier, with its noncollapsed
degenerate label and all its literal ordinal positions. -/
noncomputable def fatCellLabel (X : SSet.{u}) (q : X.fatRealization) : FatCell X :=
  (X.fatInteriorEquiv.symm q).1

private def originalMonicCarrierLabel (X : SSet.{u}) (z : MonicCarrier X) : X.FatCell :=
  ⟨z.occurrence.unop.1.unop.len,z.occurrence.unop.2⟩

private theorem fatCellLabel_positiveChartAt (X : SSet.{u}) (z : MonicCarrier X)
    (p : z.occurrence.unop.1.unop.toTopObj) (pos : ∀ i, 0<p.val i) :
    X.fatCellLabel (X.fatCharacteristicAt _ z.occurrence.unop.2 p)=originalMonicCarrierLabel X z := by
  rcases z with ⟨⟨⟨a,x⟩⟩⟩
  obtain ⟨n,rfl⟩ : ∃ n, a=op (mk n) := ⟨a.unop.len,(congrArg op (mk_len a.unop)).symm⟩
  let e : X.FatInterior := ⟨⟨n,x⟩,⟨p,pos⟩⟩
  change (X.fatInteriorEquiv.symm (X.fatInteriorEquiv e)).1=e.1
  rw [Equiv.symm_apply_apply]

private def carrierOfFirstFlag (X : SSet.{u}) (c : InteriorCellLabel (FirstFlagNerve X)) :
    X.FatCell :=
  originalMonicCarrierLabel X (c.2.val.obj (Fin.last c.1))

theorem fatCellLabel_from_firstFlag (X : SSet.{u}) (p : SSet.nnToTop.obj (FirstFlagNerve X)) :
    X.fatCellLabel (X.monicFlagFatHomeomorph p) =
      carrierOfFirstFlag X ((FirstFlagNerve X).cellLabel p) := by
  let N := FirstFlagNerve X
  obtain ⟨n,F,t,rfl,pos⟩ := N.exists_positive_nondegenerate_characteristic_preimage p
  have h : N.cellLabel (N.characteristicMapAt (mk n) F.val t) = ⟨n,F⟩ := by
    unfold cellLabel
    rw [N.interiorRepresentative_of_positive_nondegenerate F t pos]
  rw [h,X.monicFlagFatHomeomorph_apply,monicFlagToFat_characteristic]
  exact X.fatCellLabel_positiveChartAt (F.val.obj (Fin.last n))
    (monicFlagNestedCoordinates F.val t) (flagOccurrence_coordinate_positive F.val t pos)

/-- Any compact subset of fat realization meets only finitely many
actual full positive cell labels, even if some of them are degenerate
as simplices of X. -/
theorem finite_fat_cell_labels_of_isCompact (X : SSet.{u}) (Z : Set X.fatRealization)
    (hZ : IsCompact Z) :
    (X.fatCellLabel '' Z).Finite := by
  let H := X.monicFlagFatHomeomorph
  have finite := (FirstFlagNerve X).finite_cell_labels_of_isCompact (H.symm '' Z)
    (hZ.image H.symm.continuous)
  apply (finite.image (carrierOfFirstFlag X)).subset
  rintro _ ⟨z,hz,rfl⟩
  have e := X.fatCellLabel_from_firstFlag (H.symm z)
  change X.fatCellLabel (H (H.symm z)) = _ at e
  rw [H.apply_symm_apply] at e
  rw [e]
  exact ⟨_,⟨H.symm z,⟨z,hz,rfl⟩,rfl⟩,rfl⟩

/-- Original occurrence face relation: the underlying ordinal remains
part of the witness, even when labels happen to repeat. -/
def FatCarrierFace {X : SSet.{u}} (a b : X.FatCell) : Prop :=
  ∃ f : mk a.1 ⟶ mk b.1, Mono f ∧ X.map f.op b.2=a.2

theorem FatCarrierFace.refl {X : SSet.{u}} (a : X.FatCell) : FatCarrierFace a a :=
  ⟨𝟙 _,inferInstance,by simp⟩

theorem FatCarrierFace.trans {X : SSet.{u}} {a b c : X.FatCell}
    (ab : FatCarrierFace a b) (bc : FatCarrierFace b c) : FatCarrierFace a c := by
  obtain ⟨f,fm,ef⟩ := ab
  obtain ⟨g,gm,eg⟩ := bc
  letI : Mono f := fm
  letI : Mono g := gm
  exact ⟨f≫g,inferInstance,by rw [op_comp,FunctorToTypes.map_comp_apply,eg,ef]⟩

private theorem finite_fat_faces {X : SSet.{u}} (b : X.FatCell) :
    ({a | FatCarrierFace a b} : Set X.FatCell).Finite := by
  let d := b.1
  let V := Σ i : Fin (d+1), {f : mk i.val ⟶ mk d // Mono f}
  let F (v : V) : X.FatCell := ⟨v.1.val,X.map v.2.val.op b.2⟩
  letI part (i : Fin (d+1)) : Finite {f : mk i.val ⟶ mk d // Mono f} := by
    letI : Finite (mk i.val ⟶ mk d) :=
      Finite.of_injective (fun f : mk i.val ⟶ mk d => f.toOrderHom.toFun)
        (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))
    infer_instance
  letI : Finite V := by
    unfold V
    classical
    letI (i : Fin (d+1)) : Fintype {f : mk i.val ⟶ mk d // Mono f} := Fintype.ofFinite _
    exact Finite.of_fintype _
  apply (Set.finite_range F).subset
  rintro ⟨n,x⟩ ⟨f,fm,h⟩
  letI : Mono f := fm
  have le : n≤d := len_le_of_mono f
  exact ⟨⟨⟨n,Nat.lt_succ_of_le le⟩,⟨f,fm⟩⟩,by change (⟨n,X.map f.op b.2⟩ : X.FatCell)=_; rw [h]⟩

/-- A compact image and any finite stock of prescribed literal carrier
labels fit jointly into one finite face-closed stock. -/
theorem compact_fat_fits_faceClosed_stock (X : SSet.{u}) (Z : Set X.fatRealization)
    (hZ : IsCompact Z) (marked : Set X.FatCell) (hm : marked.Finite) :
    ∃ stock : Set X.FatCell, stock.Finite ∧ marked⊆stock ∧
      X.fatCellLabel '' Z ⊆ stock ∧
      ∀ a b, b∈stock → FatCarrierFace a b → a∈stock := by
  let B := marked ∪ X.fatCellLabel '' Z
  have bf : B.Finite := hm.union (X.finite_fat_cell_labels_of_isCompact Z hZ)
  let stock := ⋃ b ∈ B, {a | FatCarrierFace a b}
  refine ⟨stock,bf.biUnion (fun b _ => finite_fat_faces b),?_,?_,?_⟩
  · intro a h
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Or.inl h,FatCarrierFace.refl a⟩⟩
  · intro a h
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Or.inr h,FatCarrierFace.refl a⟩⟩
  · intro a b h f
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
    obtain ⟨hc,bc⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,f.trans bc⟩⟩

end SSet

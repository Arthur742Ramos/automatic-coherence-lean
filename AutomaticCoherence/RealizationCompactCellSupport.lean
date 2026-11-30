module

public import Mathlib
public import AutomaticCoherence.RealizationCharacteristicFibers

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SSet
open SimplexCategory

/-- The cell label of a geometric point forgets only its positive coordinates. -/
def InteriorCellLabel (X : SSet.{u}) :=
  Σ n : Nat, X.nonDegenerate n

noncomputable def cellLabel (X : SSet.{u}) (p : SSet.nnToTop.obj X) : InteriorCellLabel X :=
  let r := X.interiorRepresentative p
  ⟨r.1,r.2.1⟩

private noncomputable def simplexLabel (X : SSet.{u}) {a : SimplexCategory} (x : X.obj (op a)) :
    InteriorCellLabel X :=
  let m := (X.exists_nonDegenerate (n:=a.len) x).choose
  let w := (X.exists_nonDegenerate (n:=a.len) x).choose_spec.choose_spec.choose_spec.choose
  ⟨m,w⟩

private theorem cellLabel_of_positive_face (X : SSet.{u}) {a : SimplexCategory} (x : X.obj (op a))
    {n : Nat} (f : mk n ⟶ a) [Mono f] (p : (mk n).toTopObj)
    (pp : ∀ j : Fin (n+1), 0<p.val j) :
    X.cellLabel (X.characteristicMapAt a x (toTopMap f p)) = X.simplexLabel (X.map f.op x) := by
  unfold cellLabel
  rw [X.interiorRepresentative_characteristic,
    X.normalizeRealizationPair_of_positive_face x _ f p pp rfl]
  rfl

private instance finite_ord_hom (a b : SimplexCategory) : Finite (a⟶b) :=
  Finite.of_injective (fun f : a⟶b => f.toOrderHom.toFun)
    (fun _ _ h => Hom.ext _ _ (OrderHom.ext _ _ h))

/-- A single realized characteristic simplex has only finitely many
interior cell labels in its image, including all its attached faces. -/
theorem finite_cell_labels_of_characteristic (X : SSet.{u}) (a : SimplexCategory)
    (x : X.obj (op a)) :
    (X.cellLabel '' Set.range (X.characteristicMapAt a x)).Finite := by
  classical
  let Index := Σ k : Fin (a.len+1), (mk k.val ⟶ a)
  letI (k : Fin (a.len+1)) : Fintype (mk k.val ⟶ a) := Fintype.ofFinite _
  letI : Fintype Index := inferInstanceAs (Fintype (Σ k : Fin (a.len+1), (mk k.val ⟶ a)))
  let label (idx : Index) : InteriorCellLabel X := X.simplexLabel (X.map idx.2.op x)
  apply (Set.finite_range label).subset
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  obtain ⟨k,f,hf,q,hp,pp,_⟩ := barycentricPositiveFace p
  letI : Mono f := hf
  let idx : Index := ⟨⟨k,by have h := len_le_of_mono f; simp at h; omega⟩,f⟩
  refine ⟨idx,?_⟩
  rw [←hp,X.cellLabel_of_positive_face x f q pp]

private theorem closed_of_distinct_labels (X : SSet.{u}) (B : Set (SSet.nnToTop.obj X))
    (h : Set.InjOn X.cellLabel B) : IsClosed B := by
  apply (X.realization_isClosed_iff B).mpr
  intro a x
  let C := B ∩ Set.range (X.characteristicMapAt a x)
  have fin : C.Finite := by
    apply (Set.finite_image_iff (h.mono (Set.inter_subset_left : C ⊆ B))).mp
    exact (X.finite_cell_labels_of_characteristic a x).subset
      (Set.image_mono Set.inter_subset_right)
  letI := fin.fintype
  have e : X.characteristicMapAt a x ⁻¹' B =
      ⋃ p : C, X.characteristicMapAt a x ⁻¹' {p.val} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff]
    constructor
    · intro hy
      exact ⟨⟨X.characteristicMapAt a x y,hy,⟨y,rfl⟩⟩,rfl⟩
    · rintro ⟨p,hp⟩
      rw [hp]
      exact p.property.1
  rw [e]
  exact isClosed_iUnion_of_finite (fun p => X.isClosed_characteristic_fiber a x p.val)

/-- Compact parts of the actual Mathlib realization meet only finitely
many nondegenerate open cells. The proof selects at most one point per
cell and shows all subsets of that selection are closed in the weak
topology. The closed selection is then compact and discrete. -/
theorem finite_cell_labels_of_isCompact (X : SSet.{u}) (C : Set (SSet.nnToTop.obj X))
    (hC : IsCompact C) : (X.cellLabel '' C).Finite := by
  classical
  let labels := X.cellLabel '' C
  let sel (i : labels) : SSet.nnToTop.obj X := i.property.choose
  have inC (i : labels) : sel i ∈ C := i.property.choose_spec.1
  have eq (i : labels) : X.cellLabel (sel i) = i.val := i.property.choose_spec.2
  let B := Set.range sel
  have sub : B ⊆ C := by rintro _ ⟨i,rfl⟩; exact inC i
  have label_inj : Set.InjOn X.cellLabel B := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    rw [eq,eq] at e
    exact congrArg sel (Subtype.ext e)
  have hclose (P : Set (SSet.nnToTop.obj X)) (pB : P⊆B) : IsClosed P :=
    X.closed_of_distinct_labels P (label_inj.mono pB)
  have bC : IsCompact B := hC.of_isClosed_subset (hclose B subset_rfl) sub
  have bDisc : DiscreteTopology B := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro b
    apply isClosed_compl_iff.mp
    have close : IsClosed (B \ ({b.val} : Set (SSet.nnToTop.obj X))) :=
      hclose _ Set.diff_subset
    have close' : IsClosed ((Subtype.val : B → SSet.nnToTop.obj X) ⁻¹'
        (B \ ({b.val} : Set (SSet.nnToTop.obj X)))) :=
      close.preimage continuous_subtype_val
    convert close' using 1
    ext x
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_preimage,Subtype.ext_iff,Set.mem_diff]
    exact ⟨fun h => ⟨x.property,h⟩,And.right⟩
  have bFinite := bC.finite (isDiscrete_iff_discreteTopology.mpr bDisc)
  apply (bFinite.image X.cellLabel).subset
  intro l hl
  let i : labels := ⟨l,hl⟩
  exact ⟨sel i,⟨i,rfl⟩,eq i⟩

/-- In particular every compact set is contained in a finite union
of actual nondegenerate characteristic simplices. -/
theorem isCompact_subsets_finite_characteristics (X : SSet.{u})
    (C : Set (SSet.nnToTop.obj X)) (hC : IsCompact C) :
    ∃ L : Finset (InteriorCellLabel X),
      C ⊆ ⋃ v ∈ L, Set.range (X.characteristicMapAt (mk v.1) v.2.val) := by
  classical
  let L := (X.finite_cell_labels_of_isCompact C hC).toFinset
  refine ⟨L,?_⟩
  intro x hx
  let r := X.interiorRepresentative x
  have he : X.characteristicMapAt (mk r.1) r.2.1.val r.2.2.val = x :=
    (X.interiorCellEquiv).right_inv x
  refine Set.mem_iUnion.mpr ⟨X.cellLabel x,Set.mem_iUnion.mpr ⟨?_,⟨r.2.2.val,he⟩⟩⟩
  have e : X.cellLabel x ∈ X.cellLabel '' C := ⟨x,hx,rfl⟩
  simpa [L] using e

end SSet

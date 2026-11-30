module

public import Mathlib
public import AutomaticCoherence.MonicFlagsRegularFaces

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Vertices of the true second subdivision: only nondegenerate
first-stage flags, with actual monic incidence as their ordering. -/
def RegularFlagFace (X : SSet.{u}) :=
  {z : MonicCarrier (CategoryTheory.nerve (MonicCarrier X)) // IsRegularFlagCarrier X z}

instance (X : SSet.{u}) : PartialOrder (RegularFlagFace X) where
  le a b := Nonempty (a.val ⟶ b.val)
  le_refl a := ⟨𝟙 a.val⟩
  le_trans _ _ _ hab hbc := ⟨hab.some ≫ hbc.some⟩
  le_antisymm a b hab hba := by
    apply Subtype.ext
    have dim := Nat.le_antisymm (MonicCarrier.dimension_le hab.some) (MonicCarrier.dimension_le hba.some)
    exact (MonicCarrier.arrow_eqToHom_of_dim_eq hab.some dim).choose

theorem RegularFlagFace.strict_dimension (X : SSet.{u}) :
    StrictMono (fun z : RegularFlagFace X => z.val.dimension) := by
  intro a b hab
  have le : a ≤ b := hab.le
  apply lt_of_le_of_ne (MonicCarrier.dimension_le le.some)
  intro qe
  have ao := (MonicCarrier.arrow_eqToHom_of_dim_eq le.some qe).choose
  exact (ne_of_lt hab) (Subtype.ext ao)

noncomputable def regularFlagFaceInclusion (X : SSet.{u}) :
    RegularFlagFace X ⥤ MonicCarrier (CategoryTheory.nerve (MonicCarrier X)) where
  obj a := a.val
  map {_ _} f := (leOfHom f).some
  map_id a := unique_monicArrow_to_regularFlag X _ _ a.property
  map_comp {_ _ c} _ _ := unique_monicArrow_to_regularFlag X _ _ c.property

/-- The complex is literally the clique-free finite-chain family of
the incidence poset, including its empty face. -/
def RegularFlagChain (X : SSet.{u}) (C : Finset (RegularFlagFace X)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a

theorem RegularFlagChain.hereditary {X : SSet.{u}} {A B : Finset (RegularFlagFace X)}
    (H : RegularFlagChain X B) (h : A⊆B) : RegularFlagChain X A :=
  fun a ha b hb => H a (h ha) b (h hb)

theorem nondegenerate_regularFlag_order_strict (X : SSet.{u}) {n : Nat}
    (F : (CategoryTheory.nerve (RegularFlagFace X)).nonDegenerate n) :
    StrictMono (fun i : Fin (n+1) => F.val.obj i) := by
  cases n with
  | zero =>
    intro i j h
    omega
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply lt_of_le_of_ne (leOfHom (F.val.map (homOfLE i.castSucc_le_succ)))
    intro eq
    have nd := F.property
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate,SSet.degenerate_eq_iUnion_range_σ] at nd
    apply nd
    apply Set.mem_iUnion.mpr
    let N := CategoryTheory.nerve (RegularFlagFace X)
    refine ⟨i,N.δ i.succ F.val,?_⟩
    let R := (SimplexCategory.toCat.map (SimplexCategory.σ i ≫ SimplexCategory.δ i.succ)).toFunctor
    change R ⋙ F.val=F.val
    have obj (j : Fin (n+2)) : (R ⋙ F.val).obj j=F.val.obj j := by
      change F.val.obj (R.obj j)=F.val.obj j
      have h : R.obj j = if j=i.succ then i.castSucc else j := by
        change i.succ.succAbove (i.predAbove j) = _
        by_cases h : j=i.succ
        · subst j
          rw [Fin.predAbove_succ_self,if_pos rfl]
          exact Fin.succAbove_of_castSucc_lt _ _ i.castSucc_lt_succ
        · rw [Fin.succ_succAbove_predAbove h,if_neg h]
      rw [h]
      split
      · rename_i h
        rw [h]
        exact eq
      · rfl
    let I : R ⋙ F.val ≅ F.val := NatIso.ofComponents (fun j => eqToIso (obj j))
      (fun _ => Subsingleton.elim _ _)
    exact Functor.ext_of_iso I obj

/-- Each genuine second-stage simplex has a finite vertex set that is
an actual chain, and the strict order forbids competing simplices
with the same set of vertices in that degree. -/
noncomputable def regularFlagSimplexVertices (X : SSet.{u}) {n : Nat}
    (F : (CategoryTheory.nerve (RegularFlagFace X)).nonDegenerate n) :
    Finset (RegularFlagFace X) := by
  classical exact Finset.univ.image F.val.obj

theorem regularFlagSimplexVertices_chain (X : SSet.{u}) {n : Nat}
    (F : (CategoryTheory.nerve (RegularFlagFace X)).nonDegenerate n) :
    RegularFlagChain X (regularFlagSimplexVertices X F) := by
  classical
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  have H := (nondegenerate_regularFlag_order_strict X F).monotone
  exact (le_total i j).imp (fun h => H h) (fun h => H h)

theorem regularFlagSimplexVertices_injective (X : SSet.{u}) {n : Nat} :
    Function.Injective (@regularFlagSimplexVertices X n) := by
  classical
  intro F G h
  apply Subtype.ext
  have HF := (RegularFlagFace.strict_dimension X).comp (nondegenerate_regularFlag_order_strict X F)
  have HG := (RegularFlagFace.strict_dimension X).comp (nondegenerate_regularFlag_order_strict X G)
  have rg : Set.range F.val.obj = Set.range G.val.obj := by
    have h' := congrArg (fun s : Finset (RegularFlagFace X) => (↑s : Set (RegularFlagFace X))) h
    simpa only [regularFlagSimplexVertices,Finset.coe_image,Finset.coe_univ,Set.image_univ] using h'
  have rg' : Set.range ((fun z : RegularFlagFace X => z.val.dimension) ∘ F.val.obj) =
      Set.range ((fun z : RegularFlagFace X => z.val.dimension) ∘ G.val.obj) := by
    rw [Set.range_comp,Set.range_comp,rg]
  have dim := (HF.range_inj HG).mp rg'
  have eq (i : Fin (n+1)) : F.val.obj i=G.val.obj i := by
    have hF : F.val.obj i ∈ Set.range F.val.obj := Set.mem_range_self i
    rw [rg] at hF
    obtain ⟨j,hj⟩ := hF
    have e := congrFun dim i
    change (F.val.obj i).val.dimension=(G.val.obj i).val.dimension at e
    have k := HG.injective (show (G.val.obj j).val.dimension=(G.val.obj i).val.dimension from
      (congrArg (fun z : RegularFlagFace X => z.val.dimension) hj).trans e)
    exact k ▸ hj.symm
  let I : F.val ≅ G.val := NatIso.ofComponents (fun i => eqToIso (eq i)) (fun _ => Subsingleton.elim _ _)
  exact Functor.ext_of_iso I eq

end SSet

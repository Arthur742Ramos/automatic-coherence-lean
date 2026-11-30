module

public import Mathlib
public import AutomaticCoherence.NativeTriangleBoundaryParameters
public import AutomaticCoherence.OrderedPrismRelative

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped unitInterval
namespace SSet.NativeTriangleDescendants
universe u
open SimplexCategory NativeSubdivisionCylinder OrderedPrismMass unitInterval

noncomputable section
local instance instNativeTriangleTowerGeometricTrackLocalB1 (k : Nat) : LinearOrder (L k) := stageOrder k

private theorem mapPoint {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : SSet.nnToTop.obj X) :
    SSet.nnToTop.map (f≫g) x=SSet.nnToTop.map g (SSet.nnToTop.map f x) := by
  rw [Functor.map_comp]
  rfl

def intoFull (W : SSet.{u}) : W ⟶ (⊤ : W.Subcomplex).toSSet where
  app _ := ↾fun x => ⟨x,trivial⟩
  naturality _ _ _ := rfl

theorem full_left (W : SSet.{u}) : intoFull W ≫ (⊤ : W.Subcomplex).ι=𝟙 _ := rfl

theorem step_boundary_point {X : SSet.{u}} {k : Nat} {shell : (SSet.boundary.{u} 2).toSSet ⟶ X}
    {map : (Top.{u} (k+1)).toSSet ⟶ X} (R : EraseStage k shell map)
    (H : (SSet.nnToTop.map map).hom.Homotopy
      (SSet.nnToTop.map (stageLast k ≫ R.out)).hom)
    (same : ∀ t (x : SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet),
      H (t,stageBoundaryInc k x)=H (0,stageBoundaryInc k x)) :
    ∀ t (x : SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet),
      H (t,stageBoundaryInc k x)=SSet.nnToTop.map (originalShell (k+1) ≫ shell) x := by
  intro t x
  calc
    _ = H (0,stageBoundaryInc k x) := same t x
    _ = H (1,stageBoundaryInc k x) := (same 1 x).symm
    _ = SSet.nnToTop.map (stageLast k ≫ R.out) (stageBoundaryInc k x) := H.apply_one _
    _ = _ := by
      change SSet.nnToTop.map (stageLast k ≫ R.out) (SSet.nnToTop.map (Marked.{u} (k+1)).ι x)=_
      rw [←mapPoint,←Category.assoc,stageLast_marked,Category.assoc,R.shell_eq,
        ←Category.assoc,stageLast_shell]

/-- A native cancellation step realizes to a geometric comparison
fixed on the whole actual marked subcomplex. -/
theorem EraseStage.geometric {X : SSet.{u}} {k : Nat} {shell : (SSet.boundary.{u} 2).toSSet ⟶ X}
    {map : (Top.{u} (k+1)).toSSet ⟶ X} (R : EraseStage k shell map) :
    ∃ H : (SSet.nnToTop.map map).hom.Homotopy (SSet.nnToTop.map (stageLast k ≫ R.out)).hom,
      ∀ t (x : SSet.nnToTop.obj (Marked.{u} (k+1)).toSSet),
        H (t,stageBoundaryInc k x)=SSet.nnToTop.map (originalShell (k+1) ≫ shell) x := by
  let W := Bottom.{u} k
  let A : W.Subcomplex := ⊤
  let B := (PairAt k).BottomMarked
  let L := toPreviousBottom.{u} k ≫ intoFull W
  let f₀ := A.ι ≫ fromPreviousBottom k ≫ map
  let f₁ := A.ι ≫ (PairAt k).bottomLast ≫ R.out
  let b := fromPreviousBottomMarked k ≫ originalShell (k+1) ≫ shell
  have eqPrism : prismOver B = (PairAt k).cancellationMarked := rfl
  obtain ⟨H⟩ := realizePrism_relative A B le_top R.H f₀ f₁ b
    (by rw [R.start]) (by rw [R.finish]) (by exact R.mark)
  have start : (SSet.nnToTop.map f₀).hom.comp (SSet.nnToTop.map L).hom=(SSet.nnToTop.map map).hom := by
    have e : L≫f₀=map := by
      dsimp only [L,f₀]
      simp only [←Category.assoc]
      rw [Category.assoc (toPreviousBottom k),full_left W,Category.comp_id]
      rw [(previousBottom_iso k).1,Category.id_comp]
    rw [←TopCat.hom_comp,←Functor.map_comp,e]
  have last : (SSet.nnToTop.map f₁).hom.comp (SSet.nnToTop.map L).hom=
      (SSet.nnToTop.map (stageLast k ≫ R.out)).hom := by
    have e : L≫f₁=stageLast k≫R.out := by
      dsimp only [L,f₁,stageLast]
      simp only [←Category.assoc]
      rw [Category.assoc (toPreviousBottom k),full_left W,Category.comp_id]
    rw [←TopCat.hom_comp,←Functor.map_comp,e]
  let T := (H.toHomotopy.compContinuousMap (SSet.nnToTop.map L).hom).cast start last
  refine ⟨T,step_boundary_point R T ?_⟩
  intro t x
  have nativeEq : (Marked.{u} (k+1)).ι ≫ L =
      toPreviousBottomMarked k ≫ Subfunctor.homOfLe (le_top : B ≤ A) := rfl
  have e := congrArg (fun f => SSet.nnToTop.map f x) nativeEq
  simp only [Functor.map_comp] at e
  change SSet.nnToTop.map L (stageBoundaryInc k x) =
    SSet.nnToTop.map (Subfunctor.homOfLe (le_top : B ≤ A)) (SSet.nnToTop.map (toPreviousBottomMarked k) x) at e
  change H (t,SSet.nnToTop.map L (stageBoundaryInc k x))=H (0,SSet.nnToTop.map L (stageBoundaryInc k x))
  rw [e]
  exact (H.eq_fst t (Set.mem_range_self _)).trans ((H.apply_zero _).symm)

/-- All native cancellation stages concatenate as one actual
continuous comparison on the SAME finest grid. Its original shell
value is unchanged at every intermediate time. -/
theorem EraseTower.geometric {X : SSet.{u}} {shell : (SSet.boundary.{u} 2).toSSet ⟶ X}
    {k : Nat} {map : (Top.{u} k).toSSet ⟶ X} {out : (Top.{u} 0).toSSet ⟶ X}
    (T : EraseTower shell k map out)
    (out_shell : (Marked.{u} 0).ι ≫ out = originalShell 0 ≫ shell) :
    ∃ H : (SSet.nnToTop.map map).hom.Homotopy (SSet.nnToTop.map (toBase k ≫ out)).hom,
      ∀ t (z : SSet.nnToTop.obj (Marked.{u} k).toSSet),
        H (t,SSet.nnToTop.map (Marked.{u} k).ι z)=SSet.nnToTop.map (originalShell k ≫ shell) z := by
  induction T with
  | base f =>
    have e : (SSet.nnToTop.map (toBase 0≫f)).hom=(SSet.nnToTop.map f).hom := by rw [toBase,Category.id_comp]
    refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl e.symm,?_⟩
    intro t z
    change SSet.nnToTop.map f (SSet.nnToTop.map (Marked.{u} 0).ι z)=_
    rw [←mapPoint,out_shell]
  | @succ k f out R rest ih =>
    obtain ⟨H,h⟩ := R.geometric
    obtain ⟨G,g⟩ := ih out_shell
    let j := (SSet.nnToTop.map (stageLast.{u} k)).hom
    have start : (SSet.nnToTop.map R.out).hom.comp j=(SSet.nnToTop.map (stageLast k≫R.out)).hom := by
      rw [←TopCat.hom_comp,←Functor.map_comp]
    have finish : (SSet.nnToTop.map (toBase k≫out)).hom.comp j=
        (SSet.nnToTop.map (toBase (k+1)≫out)).hom := by
      rw [←TopCat.hom_comp,←Functor.map_comp,toBase,Category.assoc]
    let sub := (G.compContinuousMap j).cast start finish
    refine ⟨H.trans sub,?_⟩
    intro t z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact h _ z
    · have eq : SSet.nnToTop.map (stageLast.{u} k) (SSet.nnToTop.map (Marked.{u} (k+1)).ι z) =
          SSet.nnToTop.map (Marked.{u} k).ι (SSet.nnToTop.map (stageLastMarked k) z) := by
        rw [←mapPoint,stageLast_marked,mapPoint]
      change G (_,SSet.nnToTop.map (stageLast k) (SSet.nnToTop.map (Marked.{u} (k+1)).ι z))=_
      rw [eq,g,←mapPoint,←Category.assoc,stageLast_shell]

end
end SSet.NativeTriangleDescendants

module

public import AutomaticCoherence.NativeRealizedTrackClasses
public import Mathlib

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses
open CategoryTheory unitInterval
universe u

variable {X : Type u} [TopologicalSpace X] {a b : X} {p q r : Path a b}

/-- A literal square with fixed endpoints is a path in the standard
compact-open space of paths from a to b. -/
noncomputable def asPath (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

noncomputable def asSquare (w : Path p q) : p.Homotopy q where
  toHomotopy := ⟨⟨fun z => w z.1 z.2,Path.continuous_uncurry_iff.mpr w.continuous⟩,
    fun t => congrArg (fun p : Path a b => p t) w.source,
    fun t => congrArg (fun p : Path a b => p t) w.target⟩
  prop' s t ht := by
    rcases ht with rfl|rfl
    · exact (w s).source.trans p.source.symm
    · exact (w s).target.trans p.target.symm

theorem square_path_inverse (H : p.Homotopy q) : asSquare (asPath H)=H := by
  apply DFunLike.coe_injective
  rfl

theorem path_square_inverse (w : Path p q) : asPath (asSquare w)=w := by
  ext s t
  rfl

/-- The two actual geometric track models identify their respective
relative homotopy relations, including all FOUR sides of the square. -/
theorem relative_iff_path_homotopic (H J : p.Homotopy q) :
    relation H J ↔ (asPath H).Homotopic (asPath J) := by
  constructor
  · rintro ⟨K⟩
    let F (z : I×I) : Path a b := {
      toFun := fun y => K (z.1,(z.2,y))
      continuous_toFun := K.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      source' := by
        rw [K.eq_fst z.1 (show (z.2,0)∈trackBoundary from Or.inr (Or.inr (Or.inl rfl)))]
        exact H.source z.2
      target' := by
        rw [K.eq_fst z.1 (show (z.2,1)∈trackBoundary from Or.inr (Or.inr (Or.inr rfl)))]
        exact H.target z.2
    }
    have cont : Continuous F := Path.continuous_uncurry_iff.mp
      (K.continuous.comp (continuous_fst.comp continuous_fst |>.prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    refine ⟨⟨⟨⟨F,cont⟩,?_,?_⟩,?_⟩⟩
    · intro x; ext y
      exact K.apply_zero (x,y)
    · intro x; ext y
      exact K.apply_one (x,y)
    · intro t x hx
      ext y
      rcases hx with rfl|rfl
      · exact K.eq_fst t (Or.inl rfl)
      · exact K.eq_fst t (Or.inr (Or.inl rfl))
  · rintro ⟨K⟩
    let R : C(I×(I×I),X) :=
      ⟨fun z => K (z.1,z.2.1) z.2.2,
        (Path.continuous_uncurry_iff.mpr K.continuous).comp
          ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))⟩
    refine ⟨⟨⟨R,?_,?_⟩,?_⟩⟩
    · intro z
      exact congrArg (fun w : Path a b => w z.2) (K.apply_zero z.1)
    · intro z
      exact congrArg (fun w : Path a b => w z.2) (K.apply_one z.1)
    · intro t z h
      obtain ⟨s,y⟩ := z
      change s=0 ∨ s=1 ∨ y=0 ∨ y=1 at h
      change K (t,s) y=H (s,y)
      rcases h with rfl|rfl|rfl|rfl
      · exact congrArg (fun w : Path a b => w y) (K.eq_fst t (by simp))
      · exact congrArg (fun w : Path a b => w y) (K.eq_fst t (by simp))
      · exact (K (t,s)).source.trans (H.source s).symm
      · exact (K (t,s)).target.trans (H.target s).symm

/-- Geometric fixed-edge track classes are the actual fundamental
groupoid homs of the standard compact-open endpoint path space. -/
noncomputable def fundamentalHomEquiv :
    Track p q ≃ (FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk q) where
  toFun := fun x => Quotient.liftOn x
    (fun H => (@Quotient.mk (Path p q) (Path.Homotopic.setoid p q)) (asPath H))
    (fun H J r => @Quotient.sound (Path p q) (Path.Homotopic.setoid p q) _ _ ((relative_iff_path_homotopic H J).mp r))
  invFun := fun x => Quotient.liftOn x
    (fun w => ofSquare (asSquare w))
    (fun w v r => (equal_iff_relative _ _).mpr
      ((relative_iff_path_homotopic _ _).mpr (by rw [path_square_inverse,path_square_inverse]; exact r)))
  left_inv x := Quotient.inductionOn x (fun H => congrArg ofSquare (square_path_inverse H))
  right_inv x := Quotient.inductionOn x (fun w => congrArg (@Quotient.mk (Path p q) (Path.Homotopic.setoid p q)) (path_square_inverse w))

theorem asPath_refl (p : Path a b) : asPath (Path.Homotopy.refl p)=Path.refl p := by
  ext s t
  rfl

theorem asPath_trans (H : p.Homotopy q) (J : q.Homotopy r) :
    asPath (H.trans J)=(asPath H).trans (asPath J) := by
  ext s t
  change (H.trans J) (s,t)=((asPath H).trans (asPath J)) s t
  rw [Path.Homotopy.trans_apply,Path.trans_apply]
  split_ifs <;> rfl

theorem asPath_symm (H : p.Homotopy q) : asPath H.symm=(asPath H).symm := by
  ext s t
  rfl

end HigherLambdaModel.Lambda.ExtensionalKan.GeometricTrackClasses

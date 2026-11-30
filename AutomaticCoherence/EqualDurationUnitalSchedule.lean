module

public import Mathlib
public import AutomaticCoherence.EqualDurationUnitalNativeTransport

@[expose] public section

open scoped unitInterval
namespace HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital
open unitInterval GeometricTrack
open private shifted_clock_eval lineTrack evaluate from EqualDurationUnitalClockTracks
open private lowTime highTime from EqualDurationUnitalAmbientClock

noncomputable section
variable {K : KanComplex}

theorem clock_monotone {a b : K.Obj} (T : Expr K a b) : Monotone (clock T) := by
  induction T with
  | unit => intro x y e; rfl
  | leaf p =>
    intro x y e
    change ((1:Nat):ℝ)*(x:ℝ)≤((1:Nat):ℝ)*(y:ℝ)
    simp only [Nat.cast_one,one_mul]
    exact e
  | node L R l r =>
    intro x y e
    rw [clock,Path.trans_apply,Path.trans_apply]
    have hxy : (x:ℝ)≤(y:ℝ) := e
    by_cases hx : (x:ℝ)≤1/2
    · by_cases hy : (y:ℝ)≤1/2
      · rw [dif_pos hx,dif_pos hy]
        exact l (show lowTime x hx≤lowTime y hy from mul_le_mul_of_nonneg_left hxy (by norm_num))
      · rw [dif_pos hx,dif_neg hy,shifted_clock_eval]
        change clock L (lowTime x hx)≤(len L:ℝ)+clock R (highTime y hy)
        exact ((clock_range L _).2).trans (le_add_of_nonneg_right (clock_range R _).1)
    · have hy : ¬ (y:ℝ)≤1/2 := fun hy => hx (hxy.trans hy)
      rw [dif_neg hx,dif_neg hy,shifted_clock_eval,shifted_clock_eval]
      change (len L:ℝ)+clock R (highTime x hx)≤(len L:ℝ)+clock R (highTime y hy)
      exact add_le_add_right (r (show highTime x hx≤highTime y hy from
        sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (by norm_num)) _)) _

/-- The continuous, nondecreasing endpoint-fixing normalized schedule
from the manuscript, including the flat slots of syntactic units. -/
def lambdaClock {a b : K.Obj} (T : Expr K a b) (h : 0<len T) : Path (0:I) 1 := by
  let f (t : I) := (clock T t)/(len T:ℝ)
  have p : (0:ℝ)<len T := by exact_mod_cast h
  have mem (t : I) : f t∈I := ⟨div_nonneg (clock_range T t).1 p.le,
    (div_le_one p).mpr (clock_range T t).2⟩
  refine ⟨⟨fun t => ⟨f t,mem t⟩,?_⟩,?_,?_⟩
  · exact ((clock T).continuous.div_const _).subtype_mk mem
  · apply Subtype.ext
    change (clock T 0)/(len T:ℝ)=0
    rw [(clock T).source,zero_div]
  · apply Subtype.ext
    change (clock T 1)/(len T:ℝ)=1
    rw [(clock T).target,div_self p.ne']

theorem lambda_monotone {a b : K.Obj} (T : Expr K a b) (h : 0<len T) : Monotone (lambdaClock T h) := by
  intro x y e
  change (clock T x)/(len T:ℝ)≤(clock T y)/(len T:ℝ)
  exact div_le_div_of_nonneg_right (clock_monotone T e) (Nat.cast_nonneg _)

theorem lambda_evaluates {a b : K.Obj} (T : Expr K a b) (h : 0<len T) (t : I) :
    uniform T (lambdaClock T h t)=path T t := by
  change (timed T).eval ((len T:ℝ)*(clock T t/(len T:ℝ)))=_
  have e : (len T:ℝ)*(clock T t/(len T:ℝ))=clock T t := by
    have h' : (len T:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
    field_simp
  rw [e,timed_clock_eval]

theorem empty_path_constant {a b : K.Obj} (T : Expr K a b) (h : len T=0) (t : I) :
    path T t=K.realizedVertex a := by
  rw [←timed_clock_eval]
  apply TimedPath.eval_source
  have e := (clock_range T t).2
  have hu : (len T:ℝ)=0 := by exact_mod_cast h
  exact e.trans_eq hu

theorem empty_reference_constant {a b : K.Obj} (T : Expr K a b) (h : len T=0) (z : I×I) :
    referenceTrack T z=K.realizedVertex a := by
  change (timed T).eval (lineTrack (affineClock (len T)) (clock T) z)=_
  apply TimedPath.eval_source
  have e := clock_range T z.2
  have he : (len T:ℝ)=0 := by exact_mod_cast h
  have c : clock T z.2=0 := le_antisymm (by simpa only [he] using e.2) e.1
  change (1-(z.1:ℝ))*((len T:ℝ)*(z.2:ℝ))+(z.1:ℝ)*clock T z.2≤0
  simp only [c,mul_zero,add_zero]
  rw [he]
  simp

/-- The exact displayed analytic reference formula for nonempty reduced
words; both affine interpolation variables and their endpoint checks
are those of the actual normalized clock. -/
theorem reference_formula {a b : K.Obj} (T : Expr K a b) (h : 0<len T) (z : I×I) :
    referenceTrack T z = uniform T (linearInterval (z.1,(z.2,lambdaClock T h z.2))) := by
  change (timed T).eval ((1-(z.1:ℝ))*((len T:ℝ)*(z.2:ℝ))+(z.1:ℝ)*clock T z.2) =
    (timed T).eval ((len T:ℝ)*((1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*(clock T z.2/(len T:ℝ))))
  congr 1
  have h' : (len T:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
  field_simp

end
end HigherLambdaModel.Lambda.ExtensionalKan.EqualDuration.Unital

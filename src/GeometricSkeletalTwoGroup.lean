import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

open CategoryTheory
namespace HigherLambdaModel.AutomaticCoherence.SkeletalExample

abbrev Bit := ZMod 2
abbrev Cochain := Bit → Bit → Bit

def omega (g h k : Bit) : Bit := g*h*k

def delta2 (b : Cochain) (g h k : Bit) : Bit :=
  b h k + b (g+h) k + b g (h+k) + b g h

def delta3 (c : Bit → Bit → Bit → Bit) (g h k l : Bit) : Bit :=
  c h k l + c (g+h) k l + c g (h+k) l + c g h (k+l) + c g h k

def gauged (b : Cochain) (g h k : Bit) : Bit :=
  omega g h k + delta2 b g h k

theorem omega_normalized (g h : Bit) :
    omega 0 g h=0 ∧ omega g 0 h=0 ∧ omega g h 0=0 := by simp [omega]

theorem omega_is_cocycle (g h k l : Bit) : delta3 omega g h k l=0 := by
  fin_cases g <;> fin_cases h <;> fin_cases k <;> fin_cases l <;> decide

theorem omega_not_coboundary : ¬ ∃ b : Cochain, delta2 b=omega := by
  rintro ⟨b,e⟩
  have h := congrFun (congrFun (congrFun e 1) 0) 1
  have j := congrFun (congrFun (congrFun e 1) 1) 1
  have doublezero (a : Bit) : a+a=0 := by fin_cases a <;> decide
  change b 0 1 + b (1+0) 1 + b 1 (0+1) + b 1 0 = 1*0*1 at h
  change b 1 1 + b (1+1) 1 + b 1 (1+1) + b 1 1 = 1*1*1 at j
  have one_add : (1:Bit)+1=0 := by decide
  have e₀ : b 0 1+b 1 0=0 := by
    simpa only [add_zero,zero_add,mul_zero,zero_mul,add_assoc,doublezero,zero_add] using h
  rw [one_add] at j
  have e₁ : b 0 1+b 1 0=1 := by
    calc
      b 0 1+b 1 0 = (b 0 1+b 1 0)+(b 1 1+b 1 1) := by rw [doublezero,add_zero]
      _ = b 1 1 + b 0 1 + b 1 0 + b 1 1 := by ac_rfl
      _ = 1 := by simpa only [one_mul] using j
  exact (by decide : (0:Bit)≠1) (e₀.symm.trans e₁)

-- Every cochain, not just normalized cochains, changes omega by a coboundary.
theorem all_gauges_cocycles : ∀ (b : Cochain) (g h k l : Bit), delta3 (gauged b) g h k l=0 := by
  decide

/-- Skeletal local groupoid: no morphisms between distinct bits, and
exactly the additive bit group of automorphisms at every bit. -/
@[ext] structure TwoCell (x y : Bit) where
  same : x=y
  weight : Bit

def localGroupoid : Groupoid Bit where
  Hom := TwoCell
  id _ := ⟨rfl,0⟩
  comp f g := ⟨f.same.trans g.same,f.weight+g.weight⟩
  id_comp f := TwoCell.ext (zero_add f.weight)
  comp_id f := TwoCell.ext (add_zero f.weight)
  assoc f g h := TwoCell.ext (add_assoc f.weight g.weight h.weight)
  inv f := ⟨f.same.symm,-f.weight⟩
  inv_comp f := TwoCell.ext (neg_add_cancel f.weight)
  comp_inv f := TwoCell.ext (add_neg_cancel f.weight)

local instance : Groupoid Bit := localGroupoid

/-- The groupoid has no 2-cells across distinct 1-cells. -/
theorem no_cross_cells {x y : Bit} (e : x≠y) : IsEmpty (x ⟶ y) :=
  ⟨fun h => e h.same⟩

private def weightedIso {p q : Bit} (e : p=q) (a : Bit) : p ≅ q where
  hom := ⟨e,a⟩
  inv := ⟨e.symm,-a⟩
  hom_inv_id := TwoCell.ext (add_neg_cancel a)
  inv_hom_id := TwoCell.ext (neg_add_cancel a)

private theorem weight_cancel (x y : Bit) : x+y-y=x := add_sub_cancel_right x y

private theorem pentagon_weights (g h k l : Bit) :
    omega g h k + (omega g (h+k) l + omega h k l) =
      omega (g+h) k l + omega g h (k+l) := by
  fin_cases g <;> fin_cases h <;> fin_cases k <;> fin_cases l <;> decide

private def buildSkeletal (w : Bit → Bit → Bit → Bit) (l r : Bit → Bit)
    (pentagon : ∀ g h k l, w g h k + (w g (h+k) l + w h k l)=w (g+h) k l+w g h (k+l))
    (triangle : ∀ p q, w p 0 q + l q = r p) : Bicategory Unit where
  Hom _ _ := Bit
  id _ := 0
  comp g h := g+h
  homCategory _ _ := localGroupoid.toCategory
  whiskerLeft := fun {_ _ _} p {_ _} η => ⟨congrArg (p+·) η.same,η.weight⟩
  whiskerRight := fun {_ _ _} {_ _} η p => ⟨congrArg (·+p) η.same,η.weight⟩
  associator p q r := weightedIso (add_assoc p q r) (w p q r)
  leftUnitor p := weightedIso (zero_add p) (l p)
  rightUnitor p := weightedIso (add_zero p) (r p)
  whiskerLeft_id _ _ := TwoCell.ext rfl
  whiskerLeft_comp := by intros; exact TwoCell.ext rfl
  id_whiskerLeft := by
    intro a b f g η
    have e := η.same
    subst g
    apply TwoCell.ext
    change η.weight = l f+(η.weight+(-l f))
    abel
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    have e := η.same
    subst h'
    apply TwoCell.ext
    change η.weight = w f g h+(η.weight+(-w f g h))
    abel
  id_whiskerRight _ _ := TwoCell.ext rfl
  comp_whiskerRight := by intros; exact TwoCell.ext rfl
  whiskerRight_id := by
    intro a b f g η
    have e := η.same
    subst g
    apply TwoCell.ext
    change η.weight = r f+(η.weight+(-r f))
    abel
  whiskerRight_comp := by
    intro a b c d f f' η g h
    have e := η.same
    subst f'
    apply TwoCell.ext
    change η.weight = -w f g h+(η.weight+w f g h)
    abel
  whisker_assoc := by
    intro a b c d f g g' η h
    have e := η.same
    subst g'
    apply TwoCell.ext
    change η.weight = w f g h+(η.weight+(-w f g h))
    abel
  whisker_exchange η θ := TwoCell.ext (add_comm θ.weight η.weight)
  pentagon g h k l := TwoCell.ext (pentagon g h k l)
  triangle p q := TwoCell.ext (triangle p q)

/-- The actual one-object bicategory presenting the manuscript's
skeletal 2-group, with nontrivial associator, not an extensional
lambda model and not a categorical strictification obstruction. -/
def skeletalBicategory : Bicategory Unit :=
  buildSkeletal omega (fun _ => 0) (fun _ => 0) pentagon_weights (by intro p q; simp [omega])

theorem all_gauge_pentagons : ∀ (b : Cochain) (g h k l : Bit),
    gauged b g h k + (gauged b g (h+k) l + gauged b h k l) =
      gauged b (g+h) k l + gauged b g h (k+l) := by decide

theorem all_gauge_triangles : ∀ (b : Cochain) (p q : Bit),
    gauged b p 0 q + b 0 q = b p 0 := by decide

/-- All 16 comparison cochains give actual bicategory structures,
including non-normalized cochains. Both unit constraints are transported. -/
def skeletalGauge (b : Cochain) : Bicategory Unit :=
  buildSkeletal (gauged b) (b 0) (fun p => b p 0)
    (all_gauge_pentagons b) (all_gauge_triangles b)

theorem nonzero_associator :
    letI := skeletalBicategory
    (Bicategory.associator (a:=()) (b:=()) (c:=()) (d:=()) (1:Bit) (1:Bit) (1:Bit)).hom.weight = 1 := by
  decide

end HigherLambdaModel.AutomaticCoherence.SkeletalExample

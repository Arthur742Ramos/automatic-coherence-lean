import NaturalCoherence.CircleWeq
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Composition of loops and the winding number as a group isomorphism

`CircleWeq.lean` identifies `π₁` of the free circle and of `BZ` with `ℤ` as sets. This file adds
the composition of loops and shows that the winding number turns it into addition.

* Composition uses Mathlib's `PtSimplex.MulStruct f g fg 0`: a `2`-simplex with faces
  `d₂ = f`, `d₀ = g`, `d₁ = fg`. In a Kan complex such a composite always exists
  (`PtSimplex.MulStruct.nonempty`).
* `Cover.wind_mul`: for any cocycle `φ : B ⟶ BZ` and any such `2`-simplex,
  `wind (fg) = wind f + wind g`. `Cover.wind_const`: the constant loop has winding number `0`.
* Assume `B` is a Kan complex and `windClass φ` is injective at `x` (true for the free circle and
  for `BZ`). `Cover.mulClass`: the class of any composite of representatives; it is well defined
  (`mulClass_mk`: every `MulStruct` composite gives the same class), and
  `windClass_mulClass`: `windClass (a * b) = windClass a + windClass b`.
* If `windClass φ` is bijective at `x`: `Cover.π₁Group` is a group structure on
  `HomotopyClasses B 1 x` whose multiplication is `mulClass` (`π₁Group_mul`) and whose unit is
  the class of the constant loop (`π₁Group_one`), and `Cover.windMulEquiv` is a group
  isomorphism with `Multiplicative ℤ` given by the winding number.
* `windMulEquiv_circle`, `windMulEquiv_BZ`: the two instances. With the group law of loops,
  `π₁(U F circle, x) ≅ ℤ` and `π₁(BZ, *) ≅ ℤ` as groups.

Not done here: a group structure on `HomotopyClasses X n x` for a general Kan complex (Mathlib at
this pin has `MulStruct` and associativity data, but not the group); well-definedness of
`mulClass` is derived from injectivity of the winding number, not from general homotopy theory.
-/

open CategoryTheory Simplicial SSet

universe u

namespace NaturalCoherence

namespace Cover

variable {B : SSet.{u}} (φ : B ⟶ BZ.{u})

/-- The winding number is additive along a composition `2`-simplex. -/
lemma wind_mul {x : B _⦋0⦌} {f g fg : B.PtSimplex 1 x} (h : PtSimplex.MulStruct f g fg 0) :
    wind φ fg = wind φ f + wind φ g := by
  have e0 : stdSimplex.δ 0 ≫ h.map = g.map := h.δ_castSucc_castSucc_map
  have e1 : stdSimplex.δ 1 ≫ h.map = fg.map := h.δ_succ_castSucc_map
  have e2 : stdSimplex.δ 2 ≫ h.map = f.map := h.δ_succ_succ_map
  have h0 : wind φ g = coc φ (yonedaEquiv h.map) 1 2 := by
    rw [wind, ← e0, coc_face]; rfl
  have h1 : wind φ fg = coc φ (yonedaEquiv h.map) 0 2 := by
    rw [wind, ← e1, coc_face]; rfl
  have h2 : wind φ f = coc φ (yonedaEquiv h.map) 0 1 := by
    rw [wind, ← e2, coc_face]; rfl
  have := coc_add φ (yonedaEquiv h.map) 0 1 2
  omega

/-- The constant loop has winding number `0`. -/
lemma wind_const (x : B _⦋0⦌) : wind φ (RelativeMorphism.const : B.PtSimplex 1 x) = 0 :=
  coc_const_edge φ x 0 1

lemma windClass_one (x : B _⦋0⦌) : windClass φ (HomotopyClasses.one : HomotopyClasses B 1 x) = 0 :=
  wind_const φ x

section Mul

variable [KanComplex B] {x : B _⦋0⦌}

/-- A chosen composite of two loops (a `MulStruct` filler of `Λ[2, 1]`). -/
noncomputable def comp (f g : B.PtSimplex 1 x) : B.PtSimplex 1 x :=
  (PtSimplex.MulStruct.nonempty f g 0).choose

lemma nonempty_mulStruct_comp (f g : B.PtSimplex 1 x) :
    Nonempty (PtSimplex.MulStruct f g (comp f g) 0) :=
  (PtSimplex.MulStruct.nonempty f g 0).choose_spec

lemma wind_comp (f g : B.PtSimplex 1 x) : wind φ (comp f g) = wind φ f + wind φ g :=
  wind_mul φ (nonempty_mulStruct_comp f g).some

variable (hinj : Function.Injective (windClass φ (x := x)))
include hinj

/-- **Composition of loop classes**: the class of any composite of representatives. -/
noncomputable def mulClass (a b : HomotopyClasses B 1 x) : HomotopyClasses B 1 x :=
  Quot.lift₂ (fun f g => HomotopyClasses.mk (comp f g))
    (fun f g g' ⟨r⟩ => hinj (by
      change wind φ (comp f g) = wind φ (comp f g')
      rw [wind_comp, wind_comp, wind_eq_of_relStruct φ r]))
    (fun f f' g ⟨r⟩ => hinj (by
      change wind φ (comp f g) = wind φ (comp f' g)
      rw [wind_comp, wind_comp, wind_eq_of_relStruct φ r]))
    a b

/-- **The composite does not depend on the choice of `2`-simplex.** -/
lemma mulClass_mk {f g fg : B.PtSimplex 1 x} (h : PtSimplex.MulStruct f g fg 0) :
    mulClass φ hinj (HomotopyClasses.mk f) (HomotopyClasses.mk g) = HomotopyClasses.mk fg :=
  hinj (by
    change wind φ (comp f g) = wind φ fg
    rw [wind_comp, wind_mul φ h])

/-- **The winding number of a composite is the sum.** -/
lemma windClass_mulClass (a b : HomotopyClasses B 1 x) :
    windClass φ (mulClass φ hinj a b) = windClass φ a + windClass φ b := by
  induction a using Quot.ind
  induction b using Quot.ind
  exact wind_comp φ _ _

end Mul

section Group

variable {x : B _⦋0⦌} (hbij : Function.Bijective (windClass φ (x := x)))

/-- The winding number as an equivalence with `Multiplicative ℤ`. -/
noncomputable def windEquiv : HomotopyClasses B 1 x ≃ Multiplicative ℤ :=
  (Equiv.ofBijective _ hbij).trans Multiplicative.ofAdd

/-- **The group `π₁(B, x)`**, with multiplication the composition of loops (`π₁Group_mul`). -/
noncomputable abbrev π₁Group : Group (HomotopyClasses B 1 x) := (windEquiv φ hbij).group

lemma π₁Group_mul [KanComplex B] (a b : HomotopyClasses B 1 x) :
    (π₁Group φ hbij).mul a b = mulClass φ hbij.1 a b := by
  apply (windEquiv φ hbij).injective
  change windEquiv φ hbij ((windEquiv φ hbij).symm (windEquiv φ hbij a * windEquiv φ hbij b)) = _
  rw [Equiv.apply_symm_apply]
  change Multiplicative.ofAdd (windClass φ a) * Multiplicative.ofAdd (windClass φ b) =
    Multiplicative.ofAdd (windClass φ (mulClass φ hbij.1 a b))
  rw [windClass_mulClass, ofAdd_add]

lemma π₁Group_one : (π₁Group φ hbij).one = HomotopyClasses.one := by
  apply (windEquiv φ hbij).injective
  change windEquiv φ hbij ((windEquiv φ hbij).symm 1) = _
  rw [Equiv.apply_symm_apply]
  change (1 : Multiplicative ℤ) = Multiplicative.ofAdd (windClass φ HomotopyClasses.one)
  rw [windClass_one, ofAdd_zero]

/-- **The winding number is a group isomorphism `π₁(B, x) ≅ ℤ`.** -/
noncomputable def windMulEquiv :
    @MulEquiv (HomotopyClasses B 1 x) (Multiplicative ℤ) (π₁Group φ hbij).toMul _ :=
  letI := π₁Group φ hbij
  { windEquiv φ hbij with
    map_mul' := fun a b => by
      change windEquiv φ hbij ((windEquiv φ hbij).symm _) = _
      rw [Equiv.apply_symm_apply] }

lemma windMulEquiv_apply (a : HomotopyClasses B 1 x) :
    windMulEquiv φ hbij a = Multiplicative.ofAdd (windClass φ a) := rfl

end Group

end Cover

open Cover

/-- **`π₁` of the free circle is `ℤ` as a group**, at every vertex, with the composition of
loops. -/
noncomputable def windMulEquiv_circle (x : (free circle.{u}).X _⦋0⦌) :
    @MulEquiv (HomotopyClasses (free circle.{u}).X 1 x) (Multiplicative ℤ)
      (π₁Group circleCoc.{u} (windClass_bijective_circle x)).toMul _ :=
  windMulEquiv circleCoc.{u} (windClass_bijective_circle x)

/-- **`π₁(BZ, *)` is `ℤ` as a group**, with the composition of loops. -/
noncomputable def windMulEquiv_BZ (x : BZ.{u} _⦋0⦌) :
    @MulEquiv (HomotopyClasses BZ.{u} 1 x) (Multiplicative ℤ)
      (π₁Group (𝟙 BZ.{u}) (windClass_bijective_BZ x)).toMul _ :=
  windMulEquiv (𝟙 BZ.{u}) (windClass_bijective_BZ x)

/-- In the free circle, the class of a composite of loops has winding number the sum. -/
theorem windClass_circle_mulStruct {x : (free circle.{u}).X _⦋0⦌}
    {f g fg : (free circle.{u}).X.PtSimplex 1 x} (h : PtSimplex.MulStruct f g fg 0) :
    windClass circleCoc.{u} (HomotopyClasses.mk fg) =
      windClass circleCoc.{u} (HomotopyClasses.mk f) +
        windClass circleCoc.{u} (HomotopyClasses.mk g) :=
  wind_mul _ h

end NaturalCoherence

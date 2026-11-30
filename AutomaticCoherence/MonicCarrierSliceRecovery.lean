module

public import Mathlib
public import AutomaticCoherence.Compat.FunctorToTypes
public import AutomaticCoherence.MonicFlagOccurrenceProfile

@[expose] public section

open CategoryTheory Opposite
namespace SSet
open SimplexCategory

/-- Forget only the simplex label. On arrows between fixed labels this
is faithful, and all its arrows are injective ordinal maps. -/
def MonicCarrier.ordinalFunctor (X : SSet.{u}) : MonicCarrier X ⥤ SimplexCategory where
  obj a := a.occurrence.unop.1.unop
  map f := carrierOrdinalMap f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance (X : SSet.{u}) : (MonicCarrier.ordinalFunctor X).Faithful where
  map_injective h := by
    apply Subtype.ext
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext X
    exact congrArg Quiver.Hom.op h

instance monicCarrier_hom_mono {X : SSet.{u}} {a b : MonicCarrier X} (f : a ⟶ b) :
    Mono f where
  right_cancellation g h e := by
    apply (MonicCarrier.ordinalFunctor X).map_injective
    have e' := congrArg (MonicCarrier.ordinalFunctor X).map e
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at e'
    letI : Mono ((MonicCarrier.ordinalFunctor X).map f) := f.property
    exact (cancel_mono ((MonicCarrier.ordinalFunctor X).map f)).mp e'

private theorem eqToHom_precomp_range {a b c : SimplexCategory} (h : a=b) (f : b ⟶ c) :
    Set.range (eqToHom h ≫ f).toOrderHom = Set.range f.toOrderHom := by
  subst b
  rw [eqToHom_refl,Category.id_comp]

private theorem eqToHom_precomp_injective {a b c : SimplexCategory} (h : a=b) (f : b ⟶ c)
    (fi : Function.Injective f.toOrderHom) :
    Function.Injective (eqToHom h ≫ f).toOrderHom := by
  subst b
  simpa only [eqToHom_refl,Category.id_comp] using fi

/-- Two injective occurrences in the very same terminal labelled cell are
identical in its slice exactly when their literal coordinate ranges agree. -/
theorem MonicCarrier.recover_occurrence_from_range {X : SSet.{u}} {a b z : MonicCarrier X}
    (f : a ⟶ z) (g : b ⟶ z)
    (e : Set.range ((MonicCarrier.ordinalFunctor X).map f).toOrderHom =
         Set.range ((MonicCarrier.ordinalFunctor X).map g).toOrderHom) :
    ∃ h : a=b, eqToHom h ≫ g=f := by
  let P := MonicCarrier.ordinalFunctor X
  have fm : Mono (P.map f) := f.property
  have gm : Mono (P.map g) := g.property
  have fi := mono_iff_injective.mp fm
  have gi := mono_iff_injective.mp gm
  have hc := congrArg (fun s : Set (Fin ((P.obj z).len+1)) => Nat.card s) e
  dsimp only at hc
  rw [Nat.card_range_of_injective fi,Nat.card_range_of_injective gi,Nat.card_fin,Nat.card_fin] at hc
  have od : P.obj a = P.obj b := SimplexCategory.ext _ _ (Nat.succ.inj hc)
  have ord : P.map f = eqToHom od ≫ P.map g := by
    let k : P.obj a ⟶ P.obj z := eqToHom od ≫ P.map g
    have rk := eqToHom_precomp_range od (P.map g)
    have ki := eqToHom_precomp_injective od (P.map g) gi
    have fs := (P.map f).toOrderHom.monotone.strictMono_of_injective fi
    have ks := k.toOrderHom.monotone.strictMono_of_injective ki
    exact Hom.ext _ _ (OrderHom.ext _ _ ((fs.range_inj ks).mp (e.trans rk.symm)))
  have h_op : b.occurrence.unop.1 = a.occurrence.unop.1 := congrArg op od.symm
  have ol : (P.map f).op = (P.map g).op ≫ eqToHom h_op := by
    rw [ord,op_comp,eqToHom_op]
  have lab : X.map (eqToHom h_op) b.occurrence.unop.2=a.occurrence.unop.2 := by
    have h := carrierOrdinalMap_label f.val
    change X.map (P.map f).op z.occurrence.unop.2 = _ at h
    rwa [ol,FunctorToTypes.map_comp_apply,show X.map (P.map g).op z.occurrence.unop.2 =
      b.occurrence.unop.2 from carrierOrdinalMap_label g.val] at h
  have h : a=b := congrArg MonicCarrier.mk (congrArg op
    (Functor.Elements.ext b.occurrence.unop a.occurrence.unop h_op lab).symm)
  subst b
  refine ⟨rfl,?_⟩
  apply P.map_injective
  rw [eqToHom_refl,Category.id_comp]
  simpa only [eqToHom_refl,Category.id_comp] using ord.symm


/-- An occurrence flag is scrambled by no hidden incidence choices once
the ranges of all its maps into one fixed terminal labelled cell are fixed. -/
theorem MonicCarrier.flags_eq_of_terminal_ranges {X : SSet.{u}} {n : Nat}
    (F G : ComposableArrows (MonicCarrier X) n) {z : MonicCarrier X}
    (terminalF : F.obj (Fin.last n) ⟶ z) (terminalG : G.obj (Fin.last n) ⟶ z)
    (same : ∀ i : Fin (n+1),
      Set.range ((MonicCarrier.ordinalFunctor X).map
        (F.map (homOfLE (Fin.le_last i)) ≫ terminalF)).toOrderHom =
      Set.range ((MonicCarrier.ordinalFunctor X).map
        (G.map (homOfLE (Fin.le_last i)) ≫ terminalG)).toOrderHom) :
    F=G := by
  let f (i : Fin (n+1)) := F.map (homOfLE (Fin.le_last i)) ≫ terminalF
  let g (i : Fin (n+1)) := G.map (homOfLE (Fin.le_last i)) ≫ terminalG
  have recover (i : Fin (n+1)) := MonicCarrier.recover_occurrence_from_range (f i) (g i) (same i)
  let E (i : Fin (n+1)) := (recover i).choose
  have he (i : Fin (n+1)) : eqToHom (E i) ≫ g i = f i := (recover i).choose_spec
  have nf {i j : Fin (n+1)} (u : i ⟶ j) : F.map u ≫ f j = f i := by
    dsimp only [f]
    rw [←Category.assoc,←CategoryTheory.Functor.map_comp,
      show u ≫ homOfLE (Fin.le_last j) = homOfLE (Fin.le_last i) from Subsingleton.elim _ _]
  have ng {i j : Fin (n+1)} (u : i ⟶ j) : G.map u ≫ g j = g i := by
    dsimp only [g]
    rw [←Category.assoc,←CategoryTheory.Functor.map_comp,
      show u ≫ homOfLE (Fin.le_last j) = homOfLE (Fin.le_last i) from Subsingleton.elim _ _]
  let iso : F ≅ G := NatIso.ofComponents (fun i => eqToIso (E i)) (by
    intro i j u
    change F.map u ≫ eqToHom (E j) = eqToHom (E i) ≫ G.map u
    apply (cancel_mono (g j)).mp
    rw [Category.assoc,Category.assoc,he,ng,nf,he])
  exact Functor.ext_of_iso iso E

end SSet

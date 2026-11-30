module

public import Mathlib
public import AutomaticCoherence.FatRealizationBlockHomotopy

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval
namespace SimplexCategory

open private Blocks Blocks.mk Blocks.tag blockKey blockOrder expandedDimension output from BarycentricBlockExpansion

private def blockSquareTag {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) :
    Blocks f' → Blocks f
  | Blocks.mk (.inl j) => Blocks.mk (.inl (h.toOrderHom j))
  | Blocks.mk (.inr i) => Blocks.mk (.inr (g.toOrderHom i))

private theorem blockSquareTag_monotone {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] (comm : f'≫h=g≫f) :
    Monotone (blockSquareTag f f' g h) := by
  have hs := h.toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.mp (inferInstance : Mono h))
  have sq (i : Fin (n'+1)) : h.toOrderHom (f'.toOrderHom i)=f.toOrderHom (g.toOrderHom i) :=
    congrArg (fun k : mk n' ⟶ mk m => k.toOrderHom i) comm
  rintro ⟨i⟩ ⟨j⟩ order
  change blockKey f' (Blocks.mk i) ≤ blockKey f' (Blocks.mk j) at order
  change blockKey f (blockSquareTag f f' g h (Blocks.mk i)) ≤
    blockKey f (blockSquareTag f f' g h (Blocks.mk j))
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have C := Prod.Lex.toLex_le_toLex'.mp order
      exact Prod.Lex.toLex_le_toLex'.mpr ⟨hs.monotone C.1,fun _ => le_rfl⟩
    | inr j =>
      have C := Prod.Lex.toLex_le_toLex'.mp order
      exact Prod.Lex.toLex_le_toLex'.mpr ⟨(hs.monotone C.1).trans_eq (sq j),fun _ => bot_le⟩
  | inr i =>
    cases j with
    | inl j =>
      have C := Prod.Lex.toLex_le_toLex.mp order
      rcases C with C|⟨_,C⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (.inl ((sq i).symm.trans_lt (hs C)))
      · simp at C
    | inr j =>
      have C := Prod.Lex.toLex_le_toLex'.mp order
      refine Prod.Lex.toLex_le_toLex'.mpr ⟨(sq i).symm.trans_le ((hs.monotone C.1).trans_eq (sq j)),?_⟩
      intro e
      have q : f'.toOrderHom i=f'.toOrderHom j := hs.injective ((sq i).trans (e.trans (sq j).symm))
      exact WithBot.coe_le_coe.mpr (g.toOrderHom.monotone (WithBot.coe_le_coe.mp (C.2 q)))

/-- A commuting ordinal square with monic coarse edge strictly
preserves the padded arrangement after dropping entire zero blocks. -/
noncomputable def blockSquareMap {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] (comm : f'≫h=g≫f) :
    expandedDimension n' m' ⟶ expandedDimension n m :=
  Hom.mk ⟨fun i => (blockOrder f).symm (blockSquareTag f f' g h (blockOrder f' i)),
    (blockOrder f).symm.monotone.comp ((blockSquareTag_monotone f f' g h comm).comp (blockOrder f').monotone)⟩

theorem blockSquareMap_mono {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] [Mono g] (comm : f'≫h=g≫f) :
    Mono (blockSquareMap f f' g h comm) := by
  apply mono_iff_injective.mpr
  have inj : Function.Injective (blockSquareTag f f' g h) := by
    rintro ⟨a⟩ ⟨b⟩ e
    have hE := congrArg Blocks.tag e
    cases a <;> cases b <;> simp [blockSquareTag] at hE ⊢
    · exact (mono_iff_injective.mp (inferInstance : Mono h)) hE
    · exact (mono_iff_injective.mp (inferInstance : Mono g)) hE
  exact (blockOrder f).symm.injective.comp (inj.comp (blockOrder f').injective)

theorem blockSquareMap_old {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] (comm : f'≫h=g≫f) :
    blockInsertOld f' ≫ blockSquareMap f f' g h comm = g ≫ blockInsertOld f := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change (blockOrder f).symm (blockSquareTag f f' g h ((blockOrder f') ((blockOrder f').symm (Blocks.mk (.inr i))))) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockSquareMap_fresh {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] (comm : f'≫h=g≫f) :
    blockInsertFresh f' ≫ blockSquareMap f f' g h comm = h ≫ blockInsertFresh f := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change (blockOrder f).symm (blockSquareTag f f' g h ((blockOrder f') ((blockOrder f').symm (Blocks.mk (.inl i))))) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockSquareMap_project {n n' m m' : Nat}
    (f : mk n ⟶ mk m) (f' : mk n' ⟶ mk m')
    (g : mk n' ⟶ mk n) (h : mk m' ⟶ mk m) [Mono h] (comm : f'≫h=g≫f) :
    blockSquareMap f f' g h comm ≫ blockProject f = blockProject f' ≫ h := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change output f ((blockOrder f) ((blockOrder f).symm (blockSquareTag f f' g h (blockOrder f' i))))=_
  rw [OrderIso.apply_symm_apply]
  have sq (j : Fin (n'+1)) : h.toOrderHom (f'.toOrderHom j)=f.toOrderHom (g.toOrderHom j) :=
    congrArg (fun k : mk n' ⟶ mk m => k.toOrderHom j) comm
  change output f (blockSquareTag f f' g h (blockOrder f' i)) =
    h.toOrderHom (output f' (blockOrder f' i))
  rcases blockOrder f' i with ⟨a⟩
  cases a with
  | inl j => rfl
  | inr j => exact (sq j).symm

end SimplexCategory

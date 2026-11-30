module

public import Mathlib
public import AutomaticCoherence.NativeBigroupoid

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Replace only the chosen horn fillers, keeping the native SimplicialSet
literally unchanged. -/
def KanComplex.refill (K : KanComplex)
    (fill : ∀ {n missing : Nat}, Horn K.toSimplicialSet n missing → K.Simplex (n+1))
    (spec : ∀ {n missing : Nat} (H : Horn K.toSimplicialSet n missing)
      {i : Nat}, i≤n+1 → (hne : i≠missing) → K.face n i (fill H) = H.facet i hne) :
    KanComplex where
  toSimplicialSet := K.toSimplicialSet
  fill := fill
  fill_spec := spec

/-- Data for replacing fillers of a fixed native simplicial set. -/
structure NewFillers (K : KanComplex) where
  fill : ∀ {n missing : Nat}, Horn K.toSimplicialSet n missing → K.Simplex (n+1)
  spec : ∀ {n missing : Nat} (H : Horn K.toSimplicialSet n missing)
    {i : Nat}, i≤n+1 → (hne : i≠missing) → K.face n i (fill H) = H.facet i hne

abbrev NewFillers.model {K : KanComplex} (F : NewFillers K) : KanComplex :=
  K.refill F.fill F.spec

variable {K : KanComplex} (F : NewFillers K)


def NewFillers.path {a b : K.Obj} (p : K.PathSpace a b) : F.model.PathSpace a b :=
  ⟨p.simplex,p.source,p.target⟩

def NewFillers.pathBack {a b : K.Obj} (p : F.model.PathSpace a b) : K.PathSpace a b :=
  ⟨p.simplex,p.source,p.target⟩

def NewFillers.path2 {a b : K.Obj} {p q : K.PathSpace a b} (η : K.Path2 p q) :
    F.model.Path2 (F.path p) (F.path q) :=
  ⟨η.simplex,η.face0,η.face1,η.face2⟩

def NewFillers.path2Back {a b : K.Obj} {p q : K.PathSpace a b} (η : F.model.Path2 (F.path p) (F.path q)) :
    K.Path2 p q :=
  ⟨η.simplex,η.face0,η.face1,η.face2⟩

def NewFillers.path3 {a b : K.Obj} {p q : K.PathSpace a b} {η θ : K.Path2 p q}
    (R : K.Path3 η θ) : F.model.Path3 (F.path2 η) (F.path2 θ) :=
  ⟨R.simplex,R.face0,R.face1,R.face2,R.face3⟩

def NewFillers.path3Back {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : F.model.Path2 (F.path p) (F.path q)} (R : F.model.Path3 η θ) :
    K.Path3 (F.path2Back η) (F.path2Back θ) :=
  ⟨R.simplex,R.face0,R.face1,R.face2,R.face3⟩

def NewFillers.triangle {a b c : K.Obj} {p : K.PathSpace a b} {m : K.PathSpace a c}
    {q : K.PathSpace b c} (T : K.Triangle p m q) :
    F.model.Triangle (F.path p) (F.path m) (F.path q) :=
  ⟨T.simplex,T.face0,T.face1,T.face2⟩

def NewFillers.tetrahedron {a b c d : K.Obj}
    {p01 : K.PathSpace a b} {p02 : K.PathSpace a c} {p03 : K.PathSpace a d}
    {p12 : K.PathSpace b c} {p13 : K.PathSpace b d} {p23 : K.PathSpace c d}
    {t0 : K.Triangle p12 p13 p23} {t1 : K.Triangle p02 p03 p23}
    {t2 : K.Triangle p01 p03 p13} {t3 : K.Triangle p01 p02 p12}
    (T : K.Tetrahedron t0 t1 t2 t3) :
    F.model.Tetrahedron (F.triangle t0) (F.triangle t1) (F.triangle t2) (F.triangle t3) :=
  ⟨T.simplex,T.face0,T.face1,T.face2,T.face3⟩

theorem NewFillers.path_roundtrip {a b : K.Obj} (p : K.PathSpace a b) :
    F.pathBack (F.path p) = p := rfl

theorem NewFillers.path_roundtrip_other {a b : K.Obj} (p : F.model.PathSpace a b) :
    F.path (F.pathBack p) = p := rfl

/-- The original simplex is retained on both sides of the local
equivalence, and a Path3 witness is transported in either direction
without making any new filler choices. -/
def NewFillers.localHomSame {a b : K.Obj} (p q : K.PathSpace a b) :
    VerticalClasses.Hom K p q ≃ VerticalClasses.Hom F.model (F.path p) (F.path q) where
  toFun h := Quotient.liftOn h (fun η => VerticalClasses.ofPath2 F.model (F.path2 η))
    (fun _ _ ⟨R⟩ => Quotient.sound ⟨F.path3 R⟩)
  invFun h := Quotient.liftOn h (fun η => VerticalClasses.ofPath2 K (F.path2Back η))
    (fun _ _ ⟨R⟩ => Quotient.sound ⟨F.path3Back R⟩)
  left_inv := fun h => Quotient.inductionOn h (fun _ => rfl)
  right_inv := fun h => Quotient.inductionOn h (fun _ => rfl)

/-- Vertical composition under two different filler choices has an
actual relative Path3 between its representatives. -/
def NewFillers.verticalCompComparison {a b : K.Obj} {p q r : K.PathSpace a b}
    (η : K.Path2 p q) (θ : K.Path2 q r) :
    F.model.Path3 (F.path2 (K.transPath2 η θ)) (F.model.transPath2 (F.path2 η) (F.path2 θ)) := by
  let T := K.transFillerTetrahedron η θ
  let A : F.model.Tetrahedron (F.model.reflPath2 (F.model.reflPath b)).toTriangle
      (F.path2 θ).toTriangle (F.path2 (K.transPath2 η θ)).toTriangle (F.path2 η).toTriangle :=
    ⟨T.simplex,T.face0,T.face1,T.face2,T.face3⟩
  exact F.model.tetrahedronFace2Path3 (F.model.reflPath3 (F.path2 η))
    A (F.model.transFillerTetrahedron (F.path2 η) (F.path2 θ))

/-- The quotient of native paths under a change of fillers is a genuine
functor on local groupoids. -/
def NewFillers.localFunctor (a b : K.Obj) :
    @CategoryTheory.Functor (K.PathSpace a b) (localGroupoid K a b).toCategory
      (F.model.PathSpace a b) (localGroupoid F.model a b).toCategory := by
  letI : Groupoid (K.PathSpace a b) := localGroupoid K a b
  letI : Groupoid (F.model.PathSpace a b) := localGroupoid F.model a b
  refine {
    obj := F.path
    map := fun {p q} h => F.localHomSame p q h
    map_id := ?_
    map_comp := ?_ }
  · intro p
    rfl
  · intro p q r h j
    refine Quotient.inductionOn₂ h j ?_
    intro η θ
    exact (VerticalClasses.equal_iff_path3 F.model _ _).mpr ⟨F.verticalCompComparison η θ⟩

/-- Exact comparison of the two actual selected composition triangles. -/
def NewFillers.compComparison {a b c : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c) :
    F.model.Path2 (F.path (K.compPath p q)) (F.model.compPath (F.path p) (F.path q)) :=
  F.model.trianglePath2 (F.triangle (K.compTriangle p q)) (F.model.compTriangle (F.path p) (F.path q))

/-- Exact preservation of the selected left unitor under the
composition comparison. -/
def NewFillers.leftUnitorComparison {a b : K.Obj} (p : K.PathSpace a b) :
    F.model.Path3 (F.path2 (K.leftUnitorPath2 p))
      (F.model.transPath2 (F.compComparison (K.reflPath a) p) (F.model.leftUnitorPath2 (F.path p))) := by
  let T := K.triangleComparisonTetrahedron (K.compTriangle (K.reflPath a) p) (K.sourceDegenerateTriangle p)
  let A : F.model.Tetrahedron (F.model.reflPath2 (F.path p)).toTriangle
      (F.path2 (K.leftUnitorPath2 p)).toTriangle (F.model.sourceDegenerateTriangle (F.path p))
      (F.triangle (K.compTriangle (K.reflPath a) p)) :=
    ⟨T.simplex,T.face0,T.face1,T.face2,T.face3⟩
  exact F.model.tetrahedronPath3 A
    (F.model.composeTrianglePrisms
      (F.model.triangleComparisonTetrahedron (F.triangle (K.compTriangle (K.reflPath a) p))
        (F.model.compTriangle (F.model.reflPath a) (F.path p)))
      (F.model.triangleComparisonTetrahedron (F.model.compTriangle (F.model.reflPath a) (F.path p))
        (F.model.sourceDegenerateTriangle (F.path p))))

/-- Exact preservation of the selected right unitor under the
composition comparison. -/
def NewFillers.rightUnitorComparison {a b : K.Obj} (p : K.PathSpace a b) :
    F.model.Path3 (F.path2 (K.rightUnitorPath2 p))
      (F.model.transPath2 (F.compComparison p (K.reflPath b)) (F.model.rightUnitorPath2 (F.path p))) := by
  let T := K.triangleComparisonTetrahedron (K.compTriangle p (K.reflPath b)) (K.reflPath2 p).toTriangle
  let A : F.model.Tetrahedron (F.model.reflPath2 (F.model.reflPath b)).toTriangle
      (F.path2 (K.rightUnitorPath2 p)).toTriangle (F.model.reflPath2 (F.path p)).toTriangle
      (F.triangle (K.compTriangle p (K.reflPath b))) :=
    ⟨T.simplex,T.face0,T.face1,T.face2,T.face3⟩
  exact F.model.tetrahedronPath3 A
    (F.model.composeTrianglePrisms
      (F.model.triangleComparisonTetrahedron (F.triangle (K.compTriangle p (K.reflPath b)))
        (F.model.compTriangle (F.path p) (F.model.reflPath b)))
      (F.model.triangleComparisonTetrahedron (F.model.compTriangle (F.path p) (F.model.reflPath b))
        (F.model.reflPath2 (F.path p)).toTriangle))

/-- Exact left-whisker compatibility square for the two selected systems. -/
def NewFillers.leftWhiskerComparison {a b c : K.Obj} (p : K.PathSpace a b)
    {q r : K.PathSpace b c} (η : K.Path2 q r) :
    F.model.Path3
      (F.model.transPath2 (F.path2 (K.whiskerLeftPath2 p η)) (F.compComparison p r))
      (F.model.transPath2 (F.compComparison p q) (F.model.whiskerLeftPath2 (F.path p) (F.path2 η))) := by
  let T := K.whiskerLeftTetrahedron p η
  let A : F.model.Tetrahedron (F.path2 η).toTriangle
      (F.path2 (K.whiskerLeftPath2 p η)).toTriangle
      (F.triangle (K.compTriangle p r)) (F.triangle (K.compTriangle p q)) :=
    ⟨T.simplex,T.face0,T.face1,T.face2,T.face3⟩
  exact F.model.tetrahedronPath3
    (F.model.composeParallelPrisms A
      (F.model.triangleComparisonTetrahedron (F.triangle (K.compTriangle p r))
        (F.model.compTriangle (F.path p) (F.path r)))
      (F.model.reflTriangleTetrahedron (F.path2 η).toTriangle))
    (F.model.composeParallelPrisms
      (F.model.triangleComparisonTetrahedron (F.triangle (K.compTriangle p q))
        (F.model.compTriangle (F.path p) (F.path q)))
      (F.model.whiskerLeftTetrahedron (F.path p) (F.path2 η)) (F.model.reflPath3 (F.path2 η)).toTetrahedron)

end HigherLambdaModel.Lambda.ExtensionalKan

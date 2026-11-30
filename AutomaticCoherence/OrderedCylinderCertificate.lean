module

public import Mathlib
public import AutomaticCoherence.BoundaryGridCarrierPrism

@[expose] public section

namespace SSet.OrderedCylinderCertificate

/-- The finite arithmetic action model: lower vertices are nonzero
face bitmasks, upper vertices are ordinals shifted by the mask base. -/
def base (n : Nat) : Nat := 2^(n+1)

def lower (n v : Nat) : Bool := v < base n

def originalSlot (n v i : Nat) : Bool :=
  if lower n v then v.testBit i else v-base n == i

def ltCode (n x y : Nat) : Bool :=
  if lower n y then
    lower n x && x != y && x &&& y == x
  else if lower n x then
    (List.range (n+1)).all (fun i => !x.testBit i || i ≤ y-base n)
  else
    x < y

def allChains (n : Nat) : List (List Nat) :=
  ((List.range (base n+n+1)).drop 1).foldl
    (fun L v => L ++ (L.filterMap fun c =>
      if (c.getLast?).all (fun u => ltCode n u v) then some (c++[v]) else none)) [[]]

/-- The old part has the whole bottom and every literal proper
original face cylinder. -/
def oldChain (n : Nat) (C : List Nat) : Bool :=
  C.all (lower n) || (List.range (n+1)).any (fun i => !(C.any (fun v => originalSlot n v i)))

def subsetChain (A B : List Nat) : Bool := A.all (fun x => B.contains x)

structure Step where
  upper : List Nat
  drop : Nat
deriving Repr

/-- One exact elementary collapse: the marked face has only its
recorded strict coface, so both can be removed without removing old
cells. Reversing this list yields the potential horn attachment order. -/
def collapseStep (n : Nat) (L : List (List Nat)) (s : Step) : Option (List (List Nat)) :=
  let C := s.upper
  let A := C.eraseIdx s.drop
  if s.drop < C.length && L.contains C && L.contains A &&
      !oldChain n C && !oldChain n A &&
      (L.filter (fun B => A != B && subsetChain A B)) == [C] then
    some (L.filter (fun B => B != C && B != A))
  else none

def run (n : Nat) (L : List (List Nat)) (S : List Step) : Option (List (List Nat)) :=
  S.foldlM (collapseStep n) L

def complete (n : Nat) (S : List Step) : Bool :=
  match run n (allChains n) S with
  | none => false
  | some L => L.all (oldChain n)

def certificate0 : List Step :=
  [⟨[1, 2],0⟩]

def certificate1 : List Step :=
  [⟨[1, 4, 5],0⟩,
   ⟨[1, 3, 5],1⟩,
   ⟨[2, 3, 5],0⟩]

def certificate2 : List Step :=
  [⟨[1, 8, 9, 10],0⟩,
   ⟨[1, 3, 9, 10],1⟩,
   ⟨[1, 3, 7, 10],2⟩,
   ⟨[1, 5, 7, 10],1⟩,
   ⟨[2, 3, 7, 10],0⟩,
   ⟨[2, 3, 9, 10],0⟩,
   ⟨[2, 6, 7, 10],1⟩,
   ⟨[4, 5, 7, 10],0⟩,
   ⟨[4, 6, 7, 10],0⟩,
   ⟨[2, 3, 10],0⟩,
   ⟨[4, 7, 10],0⟩]

def certificate3 : List Step :=
  [⟨[1, 16, 17, 18, 19],0⟩,
   ⟨[1, 3, 17, 18, 19],1⟩,
   ⟨[1, 3, 7, 18, 19],2⟩,
   ⟨[1, 3, 7, 15, 19],3⟩,
   ⟨[1, 3, 11, 15, 19],2⟩,
   ⟨[1, 5, 7, 15, 19],1⟩,
   ⟨[1, 5, 7, 18, 19],1⟩,
   ⟨[1, 5, 13, 15, 19],2⟩,
   ⟨[1, 9, 11, 15, 19],1⟩,
   ⟨[1, 9, 13, 15, 19],1⟩,
   ⟨[2, 3, 7, 15, 19],0⟩,
   ⟨[2, 3, 7, 18, 19],0⟩,
   ⟨[2, 3, 11, 15, 19],0⟩,
   ⟨[2, 3, 17, 18, 19],0⟩,
   ⟨[2, 6, 7, 15, 19],1⟩,
   ⟨[2, 6, 7, 18, 19],1⟩,
   ⟨[2, 6, 14, 15, 19],2⟩,
   ⟨[2, 10, 11, 15, 19],1⟩,
   ⟨[2, 10, 14, 15, 19],1⟩,
   ⟨[4, 5, 7, 15, 19],0⟩,
   ⟨[4, 5, 7, 18, 19],0⟩,
   ⟨[4, 5, 13, 15, 19],0⟩,
   ⟨[4, 6, 7, 15, 19],0⟩,
   ⟨[4, 6, 7, 18, 19],0⟩,
   ⟨[4, 6, 14, 15, 19],0⟩,
   ⟨[4, 12, 13, 15, 19],1⟩,
   ⟨[4, 12, 14, 15, 19],1⟩,
   ⟨[8, 9, 11, 15, 19],0⟩,
   ⟨[8, 9, 13, 15, 19],0⟩,
   ⟨[8, 10, 11, 15, 19],0⟩,
   ⟨[8, 10, 14, 15, 19],0⟩,
   ⟨[8, 12, 13, 15, 19],0⟩,
   ⟨[8, 12, 14, 15, 19],0⟩,
   ⟨[1, 5, 7, 19],1⟩,
   ⟨[1, 9, 15, 19],1⟩,
   ⟨[2, 3, 7, 19],0⟩,
   ⟨[2, 3, 15, 19],0⟩,
   ⟨[2, 3, 18, 19],0⟩,
   ⟨[2, 6, 7, 19],1⟩,
   ⟨[2, 10, 15, 19],1⟩,
   ⟨[4, 5, 7, 19],0⟩,
   ⟨[4, 5, 15, 19],0⟩,
   ⟨[4, 6, 7, 19],0⟩,
   ⟨[4, 6, 15, 19],0⟩,
   ⟨[4, 7, 15, 19],0⟩,
   ⟨[4, 7, 18, 19],0⟩,
   ⟨[4, 12, 15, 19],1⟩,
   ⟨[8, 9, 15, 19],0⟩,
   ⟨[8, 10, 15, 19],0⟩,
   ⟨[8, 11, 15, 19],0⟩,
   ⟨[8, 12, 15, 19],0⟩,
   ⟨[8, 13, 15, 19],0⟩,
   ⟨[8, 14, 15, 19],0⟩,
   ⟨[4, 7, 19],0⟩,
   ⟨[8, 15, 19],0⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate0_complete : complete 0 certificate0 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate1_complete : complete 1 certificate1 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate2_complete : complete 2 certificate2 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate3_complete : complete 3 certificate3 = true := by decide

end SSet.OrderedCylinderCertificate

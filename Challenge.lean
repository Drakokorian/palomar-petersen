module

public import Std

@[expose] public section

namespace GP

/-- An index modulo n and a layer, false for the outer cycle and true for the inner layer. -/
abbrev Vertex (n : Nat) := Fin n × Bool

variable {n k c : Nat}

/-- A vertex at an arbitrary integer index, including negative indices. -/
def vertexAt (hn : 0 < n) (i : Int) (b : Bool) : Vertex n :=
  (⟨(i % n).toNat, (Int.toNat_lt' hn).2 (Int.emod_lt_of_pos i (Int.natCast_pos.mpr hn))⟩, b)

/-- The layer-wise step is one on the outer cycle and k on the inner layer. -/
def layerStep (k : Nat) (b : Bool) : Int := if b then k else 1

/-- The three possible neighbors are the spoke mate and both layer neighbors. -/
def Adj (k : Nat) (x y : Vertex n) : Prop :=
  let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  y = (x.1, !x.2) ∨
  y = vertexAt hn (x.1.val - layerStep k x.2) x.2 ∨
  y = vertexAt hn (x.1.val + layerStep k x.2) x.2
/-- Least closure from N[S]. A force has an observed source with all
    neighbors other than the target already observed. Adding an already
    observed target has no effect on this closure. -/
inductive Observed (k : Nat) (S : List (Vertex n)) : Vertex n → Prop where
  | seed {x} : x ∈ S → Observed k S x
  | initial {x y} : x ∈ S → Adj k x y → Observed k S y
  | force {x y} : Observed k S x → Adj k x y →
      (∀ z, Adj k x z → z ≠ y → Observed k S z) → Observed k S y

/-- Every vertex belongs to the observation closure. -/
def PowerDominates (k : Nat) (S : List (Vertex n)) : Prop :=
  ∀ v, Observed k S v
/-- A natural number is attainable if some genuine finite seed set of
    that cardinality power dominates P(n,k). -/
def Attained (n k m : Nat) : Prop :=
  ∃ S : List (Vertex n), S.Nodup ∧ PowerDominates k S ∧ S.length = m

/-- For P(ck,k), the minimum is attained. It equals the ceiling of 2k/3
in residue class 1 of 2k modulo 3 and is that ceiling or one higher otherwise. -/
theorem powerDomination : ∀ c k : Nat, 5 ≤ c → 2 ≤ k →
    ∃ m : Nat, Attained (c*k) k m ∧ (∀ t, Attained (c*k) k t → m ≤ t) ∧
      (2*k % 3 = 1 → m = (2*k+2)/3) ∧
      (2*k % 3 = 0 ∨ 2*k % 3 = 2 → m = (2*k+2)/3 ∨ m = (2*k+2)/3 + 1) := by
  sorry
end GP

module

public import Std

@[expose] public section

/-!
Power domination in generalized Petersen graphs
Zhao–Shan–Kang, Conjecture 9 (Discuss. Math. Graph Theory 40, p. 711).
Original proof and masks: Daniel Cahill and GPT-6.2 Astra Ultra, aiXiv:2612.11491v1.
Research direction: Daniel Cahill. AI-generated Lean formalization.
Port of the Lean 4.19.0 source to Lean 4.37.1.
The original declaration GP.conjecture9 has only the two size hypotheses.
-/

/-! ## Grid -/
namespace GP
abbrev Seeds := List (Int × Bool)

def seedAt (c k : Nat) (S : Seeds) (j r : Int) (b : Bool) : Prop :=
  ∃ x ∈ S, x.2 = b ∧ ∃ t : Int, j + r * (k:Int) = x.1 + t * (c:Int) * (k:Int)

def left (j : Int) (b : Bool) := if b then j else j - 1
def right (j : Int) (b : Bool) := if b then j else j + 1
def down (r : Int) (b : Bool) := if b then r - 1 else r
def up (r : Int) (b : Bool) := if b then r + 1 else r

/-- Observation on the column-row grid with all lifts of each seed. -/
inductive Seen (c k : Nat) (S : Seeds) : Int → Int → Bool → Prop where
  | start {j r b} : seedAt c k S j r b → Seen c k S j r b
  | spoke {j r b} : seedAt c k S j r b → Seen c k S j r (!b)
  | prev {j r b} : seedAt c k S j r b → Seen c k S (left j b) (down r b) b
  | next {j r b} : seedAt c k S j r b → Seen c k S (right j b) (up r b) b
  | forceS {j r b} : Seen c k S j r b →
      Seen c k S (left j b) (down r b) b → Seen c k S (right j b) (up r b) b →
      Seen c k S j r (!b)
  | forceL {j r b} : Seen c k S j r b →
      Seen c k S j r (!b) → Seen c k S (right j b) (up r b) b →
      Seen c k S (left j b) (down r b) b
  | forceR {j r b} : Seen c k S j r b →
      Seen c k S j r (!b) → Seen c k S (left j b) (down r b) b →
      Seen c k S (right j b) (up r b) b

def GridPD (c k : Nat) (S : Seeds) := ∀ j r b, Seen c k S j r b
end GP

/-! ## Graph -/

/-!
# Finite generalized Petersen graphs

Indices are residues represented by `Fin n`. The two layers are `false` (outer)
and `true` (inner). A seed set is a duplicate-free list when taking the
minimum. Its order plays no role in the observation relation.
-/

namespace GP

abbrev Vertex (n : Nat) := Fin n × Bool

variable {n k c : Nat}

/-- A vertex at an arbitrary integer index, including negative indices. -/
def vertexAt (hn : 0 < n) (i : Int) (b : Bool) : Vertex n :=
  (⟨(i % n).toNat, (Int.toNat_lt' hn).2 (Int.emod_lt_of_pos i (Int.natCast_pos.mpr hn))⟩, b)

theorem vertexAt_val (hn : 0 < n) (i : Int) (b : Bool) :
    ((vertexAt hn i b).1.val : Int) = i % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

theorem vertexAt_rep (hn : 0 < n) (v : Vertex n) :
    vertexAt hn v.1.val v.2 = v := by
  refine Prod.ext (Fin.ext ?_) rfl
  change ((v.1.val : Int) % n).toNat = v.1.val
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- The layer-wise step is one on the outer cycle and k on the inner layer. -/
def layerStep (k : Nat) (b : Bool) : Int := if b then k else 1

/-- The three possible neighbors are the spoke mate and both layer neighbors. -/
def Adj (k : Nat) (x y : Vertex n) : Prop :=
  let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  y = (x.1, !x.2) ∨
  y = vertexAt hn (x.1.val - layerStep k x.2) x.2 ∨
  y = vertexAt hn (x.1.val + layerStep k x.2) x.2

private theorem vertexAt_shift (hn : 0 < n) (i t : Int) (b : Bool) :
    vertexAt hn ((vertexAt hn i b).1.val + t) b = vertexAt hn (i + t) b := by
  rw [vertexAt_val]
  refine Prod.ext (Fin.ext ?_) rfl
  change ((i % n + t) % n).toNat = ((i + t) % n).toNat
  rw [Int.emod_add_emod]

theorem adj_iff (hn : 0 < n) (i : Int) (b : Bool) (y : Vertex n) :
    Adj k (vertexAt hn i b) y ↔
      y = vertexAt hn i (!b) ∨
      y = vertexAt hn (i - layerStep k b) b ∨
      y = vertexAt hn (i + layerStep k b) b := by
  unfold Adj
  dsimp only
  change y = vertexAt hn i (!b) ∨
    y = vertexAt hn ((vertexAt hn i b).1.val - layerStep k b) b ∨
    y = vertexAt hn ((vertexAt hn i b).1.val + layerStep k b) b ↔ _
  rw [Int.sub_eq_add_neg, vertexAt_shift, vertexAt_shift, ← Int.sub_eq_add_neg]

theorem adj_symm {x y : Vertex n} (h : Adj k x y) : Adj k y x := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  rw [← vertexAt_rep hn x] at h ⊢
  rw [adj_iff] at h
  rcases h with rfl | rfl | rfl
  · rw [adj_iff]
    exact .inl (by simp)
  · rw [adj_iff]
    exact .inr (.inr (by rw [Int.sub_add_cancel]))
  · rw [adj_iff]
    exact .inr (.inl (by rw [Int.add_sub_cancel]))

/-- Distinct integer indices in any interval of width less than n stay distinct. -/
private theorem short_ne (hn : 0 < n) (i j : Int) (b : Bool)
    (lt : i < j) (gap : j - i < (n : Int)) :
    vertexAt hn i b ≠ vertexAt hn j b := by
  intro h
  have e := congrArg (fun v : Vertex n => (v.1.val : Int)) h.symm

  rw [vertexAt_val, vertexAt_val, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_of_lt (by omega) gap] at e
  omega

theorem adj_irrefl (hk : 1 ≤ k) (hnk : 2*k < n) (x : Vertex n) : ¬ Adj k x x := by
  have hn : 0 < n := by omega
  have hs : 1 ≤ layerStep k x.2 ∧ layerStep k x.2 ≤ (k : Int) := by
    unfold layerStep
    split <;> omega
  rw [← vertexAt_rep hn x, adj_iff]
  rintro (e | e | e)
  · have h : x.2 = !x.2 := congrArg Prod.snd e
    cases ex : x.2 <;> simp [ex] at h
  · exact short_ne hn _ _ _ (by omega) (by omega) e.symm
  · exact short_ne hn _ _ _ (by omega) (by omega) e

/-- Least closure from N[S]. A force has an observed source with all
    neighbors other than the target already observed. Adding an already
    observed target has no effect on this closure. -/
inductive Observed (k : Nat) (S : List (Vertex n)) : Vertex n → Prop where
  | seed {x} : x ∈ S → Observed k S x
  | initial {x y} : x ∈ S → Adj k x y → Observed k S y
  | force {x y} : Observed k S x → Adj k x y →
      (∀ z, Adj k x z → z ≠ y → Observed k S z) → Observed k S y

def PowerDominates (k : Nat) (S : List (Vertex n)) : Prop :=
  ∀ v, Observed k S v

theorem observed_mono {S T : List (Vertex n)} (h : ∀ x, x ∈ S → x ∈ T)
    {x : Vertex n} (o : Observed k S x) : Observed k T x := by
  induction o with
  | seed hx => exact .seed (h _ hx)
  | initial hx ha => exact .initial (h _ hx) ha
  | force _ ha _ ih ih' => exact .force ih ha ih'

/-- Remove repetitions without changing membership or increasing size. -/
private theorem distinct_sublist (S : List (Vertex n)) :
    ∃ T : List (Vertex n), T.Nodup ∧ T.length ≤ S.length ∧ (∀ x, x ∈ S ↔ x ∈ T) := by
  induction S with
  | nil => exact ⟨[], by simp⟩
  | cons a S ih =>
    obtain ⟨T, ht, hl, he⟩ := ih
    by_cases ha : a ∈ T
    · refine ⟨T, ht, by simp only [List.length_cons]; omega, fun x => ?_⟩
      rw [List.mem_cons, he]
      exact ⟨fun h => h.elim (fun h' => h' ▸ ha) id, Or.inr⟩
    · exact ⟨a :: T, List.nodup_cons.mpr ⟨ha, ht⟩, by simpa using hl, by simp [he]⟩

/-- A natural number is attainable if some genuine finite seed set of
    that cardinality power dominates P(n,k). -/
def Attained (n k m : Nat) : Prop :=
  ∃ S : List (Vertex n), S.Nodup ∧ PowerDominates k S ∧ S.length = m

private theorem attained_le (S : List (Vertex n)) (h : PowerDominates k S) :
    ∃ m, Attained n k m ∧ m ≤ S.length := by
  obtain ⟨T, ht, hl, he⟩ := distinct_sublist S
  exact ⟨T.length, ⟨T, ht, fun x => observed_mono (fun v => (he v).mp) (h x), rfl⟩, hl⟩

private theorem least_nat (P : Nat → Prop) (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ t, P t → m ≤ t := by
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases smaller : ∃ t, t < m ∧ P t
    · obtain ⟨t, hlt, hpt⟩ := smaller
      exact ih t hlt hpt
    · exact ⟨m, hm, fun t ht => Nat.le_of_not_gt (fun hlt => smaller ⟨t, hlt, ht⟩)⟩

theorem minimum_exists (n k : Nat) :
    ∃ m, Attained n k m ∧ ∀ t, Attained n k t → m ≤ t := by
  let S : List (Vertex n) := (List.finRange n).flatMap (fun i => [(i, false), (i, true)])
  have h : PowerDominates k S := by
    rintro ⟨i, b⟩
    apply Observed.seed
    refine List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    cases b <;> simp
  obtain ⟨m, hm, _⟩ := attained_le S h
  exact least_nat _ ⟨m, hm⟩

noncomputable def gammaP (n k : Nat) : Nat := Classical.choose (minimum_exists n k)

theorem gammaP_spec (n k : Nat) :
    Attained n k (gammaP n k) ∧ ∀ t, Attained n k t → gammaP n k ≤ t :=
  Classical.choose_spec (minimum_exists n k)

theorem gammaP_le (S : List (Vertex n)) (h : PowerDominates k S) :
    gammaP n k ≤ S.length := by
  obtain ⟨m, hm, hl⟩ := attained_le S h
  exact Nat.le_trans ((gammaP_spec n k).2 m hm) hl

/-! ## A constructive upper bound (Zhao, Shan and Kang, Theorem 1) -/

private theorem observe_spoke {hn : 0 < n} {S : List (Vertex n)} (i : Int)
    (h : Observed k S (vertexAt hn i false))
    (hl : Observed k S (vertexAt hn (i-1) false))
    (hr : Observed k S (vertexAt hn (i+1) false)) :
    Observed k S (vertexAt hn i true) := by
  refine .force h ((adj_iff hn i false _).mpr (.inl rfl)) ?_
  intro z hz hne
  rcases (adj_iff _ _ _ _).mp hz with he | rfl | rfl
  · exact (hne he).elim
  · exact hl
  · exact hr

private theorem observe_forward {hn : 0 < n} {S : List (Vertex n)} (i : Int) (b : Bool)
    (h : Observed k S (vertexAt hn i b))
    (hs : Observed k S (vertexAt hn i (!b)))
    (hl : Observed k S (vertexAt hn (i - layerStep k b) b)) :
    Observed k S (vertexAt hn (i + layerStep k b) b) := by
  refine .force h ((adj_iff hn i b _).mpr (.inr (.inr rfl))) ?_
  intro z hz hne
  rcases (adj_iff _ _ _ _).mp hz with rfl | rfl | he
  · exact hs
  · exact hl
  · exact (hne he).elim

/-- Seed the outer vertices at 0, 3, ..., 3a, where a = floor((2k+1)/3). -/
def spacedSeeds (hn : 0 < n) (k : Nat) : List (Vertex n) :=
  (List.range ((2*k+1)/3 + 1)).map (fun q : Nat => vertexAt hn (3*(q : Int)) false)

private theorem spaced_outer (hn : 0 < n) (k : Nat) (i : Int)
    (lo : -1 ≤ i) (hi : i ≤ 2*(k : Int)) :
    Observed k (spacedSeeds hn k) (vertexAt hn i false) := by
  let q := (i+1).toNat / 3
  have hq : q < (2*k+1)/3 + 1 := by unfold q; omega
  have hs : vertexAt hn (3*(q : Int)) false ∈ spacedSeeds hn k :=
    List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  have cases' : i = 3*(q : Int) ∨ i = 3*(q : Int) - 1 ∨ i = 3*(q : Int) + 1 := by
    unfold q
    omega
  rcases cases' with he | he | he <;> rw [he]
  · exact .seed hs
  · exact .initial hs ((adj_iff _ _ _ _).mpr (.inr (.inl rfl)))
  · exact .initial hs ((adj_iff _ _ _ _).mpr (.inr (.inr rfl)))

/-- In the first two blocks every outer vertex can force its spoke.
    Thereafter the previous two outer positions force the next outer
    vertex, while the two preceding blocks give the next inner vertex. -/
theorem spaced_dominates (hn : 0 < n) (hk : 2 ≤ k) :
    PowerDominates k (spacedSeeds hn k) := by
  have both : ∀ i : Nat, Observed k (spacedSeeds hn k) (vertexAt hn i false) ∧
      Observed k (spacedSeeds hn k) (vertexAt hn i true) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < 2*k
      · have ho := spaced_outer hn k i (by omega) (by omega)
        exact ⟨ho, observe_spoke _ ho (spaced_outer hn k _ (by omega) (by omega))
          (spaced_outer hn k _ (by omega) (by omega))⟩
      · obtain ⟨ho, hv⟩ := ih (i-1) (by omega)
        obtain ⟨ho', hv'⟩ := ih (i-k) (by omega)
        constructor
        · have hl := (ih (i-2) (by omega)).1
          rw [show ((i-2 : Nat) : Int) = ((i-1 : Nat) : Int) - layerStep k false by
            simp only [layerStep, Bool.false_eq_true, if_false]; omega] at hl
          have h := observe_forward _ false ho hv hl
          rw [show ((i-1 : Nat) : Int) + layerStep k false = i by
            simp only [layerStep, Bool.false_eq_true, if_false]; omega] at h
          exact h
        · have hl := (ih (i-2*k) (by omega)).2
          rw [show ((i-2*k : Nat) : Int) = ((i-k : Nat) : Int) - layerStep k true by
            simp only [layerStep, if_true]; omega] at hl
          have h := observe_forward _ true hv' ho' hl
          rw [show ((i-k : Nat) : Int) + layerStep k true = i by
            simp only [layerStep, if_true]; omega] at h
          exact h
  intro v
  rw [← vertexAt_rep hn v]
  cases v.2
  · exact (both _).1
  · exact (both _).2

theorem upper_bound (hn : 0 < n) (hk : 2 ≤ k) :
    gammaP n k ≤ (2*k+4)/3 := by
  have h := gammaP_le _ (spaced_dominates hn hk)
  simp only [spacedSeeds, List.length_map, List.length_range] at h
  omega

/-! ## The grid projection and lifts of finite forces

The map (j,r,b) ↦ (j + rk mod ck, b) intertwines the three neighbor
directions. The two along-layer neighbors are distinct since 2k < ck.
Thus each finite observation can be lifted to *every* representative,
even when the window used later is wider than k.
-/

def seedRepresentatives (S : List (Vertex n)) : Seeds :=
  S.map (fun v => ((v.1.val : Int), v.2))

def project (hn : 0 < c*k) (j r : Int) (b : Bool) : Vertex (c*k) :=
  vertexAt hn (j + r * (k : Int)) b

private theorem project_prev (hn : 0 < c*k) (j r : Int) (b : Bool) :
    project hn (left j b) (down r b) b =
      vertexAt hn (j + r * (k : Int) - layerStep k b) b := by
  unfold project
  congr 1
  cases b <;> simp [left, down, layerStep, Int.sub_mul] <;> omega

private theorem project_next (hn : 0 < c*k) (j r : Int) (b : Bool) :
    project hn (right j b) (up r b) b =
      vertexAt hn (j + r * (k : Int) + layerStep k b) b := by
  unfold project
  congr 1
  cases b <;> simp [right, up, layerStep, Int.add_mul] <;> omega

theorem project_adj (hn : 0 < c*k) (j r : Int) (b : Bool) (x : Vertex (c*k)) :
    Adj k (project hn j r b) x ↔
      x = project hn j r (!b) ∨
      x = project hn (left j b) (down r b) b ∨
      x = project hn (right j b) (up r b) b := by
  rw [project_prev, project_next]
  exact adj_iff _ _ _ _

theorem project_apart (hn : 0 < c*k) (hk : 2 ≤ k) (hc : 5 ≤ c)
    (j r : Int) (b : Bool) :
    project hn (left j b) (down r b) b ≠ project hn (right j b) (up r b) b := by
  have hck := Nat.mul_le_mul_right k hc
  have hs : 1 ≤ layerStep k b ∧ layerStep k b ≤ (k : Int) := by
    unfold layerStep
    split <;> omega
  rw [project_prev, project_next]
  exact short_ne hn _ _ _ (by omega) (by omega)

theorem project_layers (hn : 0 < c*k) (j r i t : Int) (b : Bool) :
    project hn j r (!b) ≠ project hn i t b := by
  intro h
  have e : (!b) = b := congrArg Prod.snd h
  cases b <;> contradiction

private theorem left_right (j : Int) (b : Bool) : left (right j b) b = j := by
  cases b <;> simp [left, right]
private theorem right_left (j : Int) (b : Bool) : right (left j b) b = j := by
  cases b <;> simp [left, right]
private theorem down_up (r : Int) (b : Bool) : down (up r b) b = r := by
  cases b <;> simp [down, up]
private theorem up_down (r : Int) (b : Bool) : up (down r b) b = r := by
  cases b <;> simp [down, up]

variable {hn : 0 < c*k} {S : List (Vertex (c*k))}

private theorem seed_lift {j r : Int} {b : Bool} (h : project hn j r b ∈ S) :
    seedAt c k (seedRepresentatives S) j r b := by
  let i := j + r * (k : Int)
  let t := i / ((c*k : Nat) : Int)
  refine ⟨(_, b), List.mem_map.mpr ⟨_, h, rfl⟩, rfl, t, ?_⟩
  change i = ((vertexAt hn i b).1.val : Int) + t * (c : Int) * k
  rw [vertexAt_val, Int.mul_assoc, ← Int.natCast_mul, Int.mul_comm t]
  exact (Int.emod_add_mul_ediv i _).symm

def EveryLift (hpos : 0 < c*k) (T : List (Vertex (c*k))) (x : Vertex (c*k)) : Prop :=
  ∀ j r b, project hpos j r b = x → Seen c k (seedRepresentatives T) j r b

private theorem initial_lift {x y : Vertex (c*k)} (hs : x ∈ S) (hadj : Adj k x y) :
    EveryLift hn S y := by
  rintro j r b rfl
  rcases (project_adj hn j r b x).mp (adj_symm hadj) with rfl | rfl | rfl
  · simpa only [Bool.not_not] using Seen.spoke (seed_lift hs)
  · simpa only [right_left, up_down] using Seen.next (seed_lift hs)
  · simpa only [left_right, down_up] using Seen.prev (seed_lift hs)

private theorem force_lift (hc : 5 ≤ c) (hk : 2 ≤ k) {x y : Vertex (c*k)}
    (hx : EveryLift hn S x) (hadj : Adj k x y)
    (other : ∀ z, Adj k x z → z ≠ y → EveryLift hn S z) :
    EveryLift hn S y := by
  rintro j r b rfl
  rcases (project_adj hn j r b x).mp (adj_symm hadj) with rfl | rfl | rfl
  · have hl := other _ ((project_adj hn j r (!b) _).mpr (.inr (.inl rfl)))
      (project_layers _ _ _ _ _ _) _ _ _ rfl
    have hr := other _ ((project_adj hn j r (!b) _).mpr (.inr (.inr rfl)))
      (project_layers _ _ _ _ _ _) _ _ _ rfl
    simpa only [Bool.not_not] using Seen.forceS (hx _ _ _ rfl) hl hr
  · have hs := other _ ((project_adj hn (left j b) (down r b) b _).mpr (.inl rfl))
      (project_layers _ _ _ _ _ _) _ _ _ rfl
    have hne := project_apart hn hk hc (left j b) (down r b) b
    rw [right_left, up_down] at hne
    have hl := other _ ((project_adj hn (left j b) (down r b) b _).mpr (.inr (.inl rfl)))
      hne _ _ _ rfl
    simpa only [right_left, up_down] using Seen.forceR (hx _ _ _ rfl) hs hl
  · have hs := other _ ((project_adj hn (right j b) (up r b) b _).mpr (.inl rfl))
      (project_layers _ _ _ _ _ _) _ _ _ rfl
    have hne := project_apart hn hk hc (right j b) (up r b) b
    rw [left_right, down_up] at hne
    have hr := other _ ((project_adj hn (right j b) (up r b) b _).mpr (.inr (.inr rfl)))
      (Ne.symm hne) _ _ _ rfl
    simpa only [left_right, down_up] using Seen.forceL (hx _ _ _ rfl) hs hr

/-- All representatives of every finite observation have a finite grid derivation. -/
theorem observed_lift (hc : 5 ≤ c) (hk : 2 ≤ k) (hpos : 0 < c*k)
    {x : Vertex (c*k)} (hx : Observed k S x) :
    ∀ j r b, project hpos j r b = x → Seen c k (seedRepresentatives S) j r b := by
  induction hx with
  | seed hs =>
    rintro j r b rfl
    exact .start (seed_lift hs)
  | initial hs ha => exact initial_lift hs ha
  | force _ ha _ ih ih' => exact force_lift hc hk ih ha ih'

theorem finite_to_grid (hc : 5 ≤ c) (hk : 2 ≤ k) (h : PowerDominates k S) :
    GridPD c k (seedRepresentatives S) := by
  have hpos : 0 < c*k := Nat.mul_pos (by omega) (by omega)
  intro j r b
  exact observed_lift hc hk hpos (h _) j r b rfl

theorem finite_lower (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k)
    (lb : ∀ T : Seeds, GridPD c k T → 2*k ≤ 3*T.length) :
    (2*k+2)/3 ≤ gammaP (c*k) k := by
  obtain ⟨S, _, hp, hl⟩ := (gammaP_spec (c*k) k).1
  have h := lb _ (finite_to_grid hc hk hp)
  simp only [seedRepresentatives, List.length_map] at h
  omega

/-- Resolve the two ceiling values using the residue of 2k. -/
theorem finish (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k)
    (lb : ∀ S : Seeds, GridPD c k S → 2*k ≤ 3*S.length) :
    (2*k % 3 = 1 → gammaP (c*k) k = (2*k+2)/3) ∧
    (2*k % 3 = 0 ∨ 2*k % 3 = 2 →
      gammaP (c*k) k = (2*k+2)/3 ∨ gammaP (c*k) k = (2*k+2)/3 + 1) := by
  have hpos : 0 < c*k := Nat.mul_pos (by omega) (by omega)
  have hlo := finite_lower c k hc hk lb
  have hhi := upper_bound hpos hk
  omega

end GP

/-! ## Rounds -/

/-! # Synchronous power-domination rounds and finite forts

This file checks the equivalence between the inductive closure used in
the proof and literal iterations of the domination and propagation rules.
In particular, full observation occurs in a single finite number of rounds.
-/

namespace GP

variable {n k : Nat} {S : List (Vertex n)}

/-- Start with the closed neighborhood. Each subsequent round keeps the
    old observations and adds the unique missing neighbor of each eligible
    observed source. -/
def Monitored (k : Nat) (S : List (Vertex n)) : Nat → Vertex n → Prop
  | 0, x => x ∈ S ∨ ∃ v ∈ S, Adj k v x
  | t+1, x => Monitored k S t x ∨
      (¬ Monitored k S t x ∧ ∃ v, Monitored k S t v ∧ Adj k v x ∧
        ∀ z, Adj k v z → z ≠ x → Monitored k S t z)

theorem monitored_mono {t u : Nat} (htu : t ≤ u) {x : Vertex n}
    (h : Monitored k S t x) : Monitored k S u x := by
  induction htu with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem monitored_observed {t : Nat} {x : Vertex n} (h : Monitored k S t x) :
    Observed k S x := by
  induction t generalizing x with
  | zero =>
    rcases h with hs | ⟨v, hv, ha⟩
    · exact .seed hs
    · exact .initial hv ha
  | succ t ih =>
    rcases h with hp | ⟨_, v, hv, ha, ho⟩
    · exact ih hp
    · exact .force (ih hv) ha (fun z hz hne => ih (ho z hz hne))

/-- The maximum of finitely many observation times suffices. -/
private theorem common_round (P : Vertex n → Prop)
    (each : ∀ x, P x → ∃ t, Monitored k S t x) :
    ∃ t, ∀ x, P x → Monitored k S t x := by
  have aux (L : List (Vertex n)) : ∃ t, ∀ x ∈ L, P x → Monitored k S t x := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨u, hu⟩ := ih
      have ha : ∃ v, P a → Monitored k S v a := by
        by_cases hp : P a
        · obtain ⟨v, hv⟩ := each a hp
          exact ⟨v, fun _ => hv⟩
        · exact ⟨0, fun h => (hp h).elim⟩
      obtain ⟨v, hv⟩ := ha
      refine ⟨max u v, ?_⟩
      intro x hx hp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact monitored_mono (Nat.le_max_right _ _) (hv hp)
      · exact monitored_mono (Nat.le_max_left _ _) (hu _ hx hp)
  obtain ⟨u, hu⟩ := aux ((List.finRange n).flatMap (fun i => [(i, false), (i, true)]))
  refine ⟨u, ?_⟩
  rintro ⟨i, b⟩ hp
  apply hu _ _ hp
  refine List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  cases b <;> simp

theorem observation_iff_round (x : Vertex n) :
    Observed k S x ↔ ∃ t, Monitored k S t x := by
  constructor
  · intro h
    induction h with
    | seed hs => exact ⟨0, Or.inl hs⟩
    | initial hs ha => exact ⟨0, Or.inr ⟨_, hs, ha⟩⟩
    | @force v y _ ha _ ih iho =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, hu⟩ := common_round (fun z => Adj k v z ∧ z ≠ y)
        (fun z hz => iho z hz.1 hz.2)
      refine ⟨max t u + 1, ?_⟩
      by_cases hy : Monitored k S (max t u) y
      · exact Or.inl hy
      · exact Or.inr ⟨hy, v, monitored_mono (Nat.le_max_left _ _) ht, ha,
          fun z hz hne => monitored_mono (Nat.le_max_right _ _) (hu z ⟨hz, hne⟩)⟩
  · rintro ⟨t, h⟩
    exact monitored_observed h

theorem powerDominates_iff_rounds :
    PowerDominates k S ↔ ∃ t, ∀ x, Monitored k S t x := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := common_round (fun _ : Vertex n => True)
      (fun x _ => (observation_iff_round x).mp (h x))
    exact ⟨t, fun x => ht x trivial⟩
  · rintro ⟨t, ht⟩ x
    exact monitored_observed (ht x)

/-- A finite fort is nonempty. An outside vertex with a neighbor in
    the fort must have a second, distinct neighbor there. -/
def FiniteFort (k : Nat) (F : Vertex n → Prop) : Prop :=
  (∃ x, F x) ∧ ∀ x, ¬ F x → ∀ y, Adj k x y → F y → ∃ z, Adj k x z ∧ z ≠ y ∧ F z

/-- A power-dominating set intersects the closed neighborhood of every fort. -/
theorem meets_fort {F : Vertex n → Prop} (hp : PowerDominates k S)
    (hf : FiniteFort k F) :
    ∃ x ∈ S, F x ∨ ∃ y, F y ∧ Adj k y x := by
  apply Classical.byContradiction
  intro disjoint
  have outside {x : Vertex n} (hx : Observed k S x) : ¬ F x := by
    induction hx with
    | seed hs => exact fun h => disjoint ⟨_, hs, .inl h⟩
    | initial hs ha => exact fun h => disjoint ⟨_, hs, .inr ⟨_, h, adj_symm ha⟩⟩
    | force _ ha _ ih iho =>
      intro h
      obtain ⟨z, hz, ne, fz⟩ := hf.2 _ ih _ ha h
      exact iho z hz ne fz
  obtain ⟨x, hx⟩ := hf.1
  exact outside (hp x) hx

end GP

/-! ## Cover -/

/-! # The finite covering argument

When t = 1 mod c the index reduction P(c(tk),tk) → P(ck,k) preserves
the three incidence directions. This file checks the covering proof of
the small-step case independently of the direct grid argument.
-/

namespace GP.Cover

variable {c k t : Nat}

/-- Reduction of a lifted vertex modulo the original circumference. -/
def reduce (hn : 0 < c*k) (x : Vertex (c*(t*k))) : Vertex (c*k) :=
  (⟨x.1.val % (c*k), Nat.mod_lt _ hn⟩, x.2)

/-- The t lifts of x have indices x, x+ck, ..., x+(t−1)ck. -/
def copy (x : Vertex (c*k)) (i : Fin t) : Vertex (c*(t*k)) :=
  (⟨x.1.val + c*k * i.val, by
    have h := Nat.mul_le_mul_right (c*k) i.isLt
    rw [Nat.succ_mul, Nat.mul_comm i.val, ← Nat.mul_left_comm c t k] at h
    omega⟩, x.2)

theorem reduce_copy (hn : 0 < c*k) (x : Vertex (c*k)) (i : Fin t) :
    reduce hn (copy x i) = x := by
  refine Prod.ext (Fin.ext ?_) rfl
  change (x.1.val + c*k * i.val) % (c*k) = x.1.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.isLt]

theorem copy_index (hn : 0 < c*k) (x : Vertex (c*k)) (i : Fin t) :
    (copy x i).1.val / (c*k) = i.val := by
  change (x.1.val + c*k * i.val) / (c*k) = i.val
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.1.isLt, Nat.zero_add]

def preimage (t : Nat) (S : List (Vertex (c*k))) : List (Vertex (c*(t*k))) :=
  S.flatMap (fun x => (List.finRange t).map (copy x))

theorem preimage_length (t : Nat) (S : List (Vertex (c*k))) :
    (preimage t S).length = t * S.length := by
  induction S with
  | nil => simp [preimage]
  | cons x S ih =>
    unfold preimage at *
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_finRange, ih, List.length_cons, Nat.mul_succ]
    omega

theorem mem_preimage (hn : 0 < c*k) (S : List (Vertex (c*k))) (x : Vertex (c*(t*k))) :
    x ∈ preimage t S ↔ reduce hn x ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx'
    rwa [reduce_copy]
  · intro hx
    let i : Fin t := ⟨x.1.val / (c*k), (Nat.div_lt_iff_lt_mul hn).mpr (by
      rw [← Nat.mul_left_comm c t k]
      exact x.1.isLt)⟩
    refine List.mem_flatMap.mpr ⟨_, hx, List.mem_map.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩⟩
    exact Prod.ext (Fin.ext (Nat.mod_add_div x.1.val (c*k))) rfl

private theorem indices_distinct (t : Nat) : (List.finRange t).Nodup := by
  have e : (List.finRange t).map Fin.val = List.range t := by
    apply List.ext_getElem
    · simp
    · intros
      simp [List.finRange]
  have h : ((List.finRange t).map Fin.val).Pairwise (· ≠ ·) := e.symm ▸ List.nodup_range
  exact (List.pairwise_map.mp h).imp (fun hne eq => hne (congrArg Fin.val eq))

theorem preimage_nodup (hn : 0 < c*k) (t : Nat) (S : List (Vertex (c*k))) (hs : S.Nodup) :
    (preimage t S).Nodup := by
  induction S with
  | nil => simp [preimage]
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.mp hs
    unfold preimage
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, ih hS, ?_⟩
    · apply (indices_distinct t).imp
      intro i j hne eq
      apply hne
      apply Fin.ext
      rw [← copy_index hn x i, ← copy_index hn x j, eq]
    · intro u hu v hv he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      have h := (mem_preimage hn S v).mp hv
      rw [← he, reduce_copy] at h
      exact hx h

/-- The extra inner increment is a multiple of ck. -/
theorem reduce_project (hn : 0 < c*k) (hm : 0 < c*(t*k)) (ht : t % c = 1)
    (j r : Int) (b : Bool) :
    reduce hn (project hm j r b) = project hn j r b := by
  have hd : ((c*k : Nat) : Int) ∣ ((c*(t*k) : Nat) : Int) := by
    refine ⟨t, ?_⟩
    rw [Nat.mul_left_comm, Int.natCast_mul t, Int.mul_comm]
  have e : ((t*k : Nat) : Int) = (k : Int) + (↑(t/c) : Int) * ((c*k : Nat) : Int) := by
    have d := Nat.mod_add_div t c
    rw [ht] at d
    have h : t*k = k + (t/c)*(c*k) := by
      calc
        t*k = (1 + c*(t/c))*k := by rw [d]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c (t/c), Nat.mul_assoc]
    rw [h, Int.natCast_add, Int.natCast_mul (t/c)]
  refine Prod.ext (Fin.ext (Int.ofNat_inj.mp ?_)) rfl
  change (( (vertexAt hm (j + r * ↑(t*k)) b).1.val % (c*k) : Nat) : Int) =
    ((vertexAt hn (j + r * k) b).1.val : Int)
  rw [Int.natCast_emod, vertexAt_val, vertexAt_val, Int.emod_emod_of_dvd _ hd,
    e, Int.mul_add, ← Int.add_assoc, ← Int.mul_assoc, Int.add_mul_emod_self_right]

private theorem representative (hm : 0 < c*(t*k)) (x : Vertex (c*(t*k))) :
    x = project hm x.1.val 0 x.2 := by
  simpa [project] using (vertexAt_rep hm x).symm

variable {hn : 0 < c*k}

/-- Every edge upstairs projects onto an edge downstairs. -/
theorem reduce_adj (ht : t % c = 1) {x y : Vertex (c*(t*k))}
    (ha : Adj (t*k) x y) : Adj k (reduce hn x) (reduce hn y) := by
  have hm : 0 < c*(t*k) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  rw [representative hm x, project_adj] at ha
  rw [representative hm x, reduce_project hn hm ht, project_adj]
  rcases ha with rfl | rfl | rfl <;> rw [reduce_project hn hm ht] <;> simp

/-- Each neighbor downstairs has a lift adjacent to any chosen source lift. -/
theorem lift_adj (ht : t % c = 1) {x : Vertex (c*(t*k))} {y : Vertex (c*k)}
    (ha : Adj k (reduce hn x) y) : ∃ z, Adj (t*k) x z ∧ reduce hn z = y := by
  have hm : 0 < c*(t*k) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  rw [representative hm x, reduce_project hn hm ht, project_adj] at ha
  rw [representative hm x]
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, (project_adj _ _ _ _ _).mpr (.inl rfl), reduce_project hn hm ht _ _ _⟩
  · exact ⟨_, (project_adj _ _ _ _ _).mpr (.inr (.inl rfl)), reduce_project hn hm ht _ _ _⟩
  · exact ⟨_, (project_adj _ _ _ _ _).mpr (.inr (.inr rfl)), reduce_project hn hm ht _ _ _⟩

/-- Different neighbors upstairs cannot project to the same neighbor. -/
theorem local_injective (hc : 5 ≤ c) (hk : 2 ≤ k) (ht : t % c = 1)
    {x y z : Vertex (c*(t*k))}
    (hy : Adj (t*k) x y) (hz : Adj (t*k) x z)
    (e : reduce hn y = reduce hn z) : y = z := by
  have hm : 0 < c*(t*k) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  rw [representative hm x, project_adj] at hy hz
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp only [reduce_project hn hm ht] at e
  · rfl
  · exact (project_layers _ _ _ _ _ _ e).elim
  · exact (project_layers _ _ _ _ _ _ e).elim
  · exact (project_layers _ _ _ _ _ _ e.symm).elim
  · rfl
  · exact (project_apart hn hk hc _ _ _ e).elim
  · exact (project_layers _ _ _ _ _ _ e.symm).elim
  · exact (project_apart hn hk hc _ _ _ e.symm).elim
  · rfl

/-- Each observation lifts to every copy. A downstairs force can be
    replayed at a source adjacent to the specified target copy. -/
theorem observe_copies (hc : 5 ≤ c) (hk : 2 ≤ k) (ht : t % c = 1)
    {S : List (Vertex (c*k))} {y : Vertex (c*k)} (h : Observed k S y) :
    ∀ x : Vertex (c*(t*k)), reduce hn x = y → Observed (t*k) (preimage t S) x := by
  induction h with
  | seed hs =>
    rintro x rfl
    exact .seed ((mem_preimage hn _ _).mpr hs)
  | initial hs ha =>
    rintro x rfl
    obtain ⟨z, hz, he⟩ := lift_adj ht (adj_symm ha)
    exact .initial ((mem_preimage hn S z).mpr (he.symm ▸ hs)) (adj_symm hz)
  | force _ ha _ ih iho =>
    rintro x rfl
    obtain ⟨z, hz, he⟩ := lift_adj ht (adj_symm ha)
    refine .force (ih z he) (adj_symm hz) ?_
    intro u hu hne
    have hu' := reduce_adj (hn := hn) ht hu
    rw [he] at hu'
    exact iho _ hu' (fun e => hne (local_injective hc hk ht hu (adj_symm hz) e)) u rfl

theorem preimage_powerDominates (hc : 5 ≤ c) (hk : 2 ≤ k) (ht : t % c = 1)
    {S : List (Vertex (c*k))} (h : PowerDominates k S) :
    PowerDominates (t*k) (preimage t S) := by
  have hpos : 0 < c*k := Nat.mul_pos (by omega) (by omega)
  intro x
  exact observe_copies (hn := hpos) hc hk ht (h _) x rfl

/-- The manuscript's original reduction, with t = c+1, includes k = 2. -/
theorem reduce_small (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k)
    (large : ∀ m : Nat, 8 ≤ m → 2*m ≤ 3 * gammaP (c*m) m) :
    2*k ≤ 3 * gammaP (c*k) k := by
  let t := c+1
  have ht : t % c = 1 := by
    unfold t
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have htk : 8 ≤ t*k := by
    have : 6 ≤ t := by unfold t; omega
    exact Nat.le_trans (show 8 ≤ 6*2 by decide) (Nat.mul_le_mul this hk)
  obtain ⟨S, _, hp, hl⟩ := (gammaP_spec (c*k) k).1
  have hu := gammaP_le _ (preimage_powerDominates hc hk ht hp)
  rw [preimage_length, hl] at hu
  have bound := Nat.le_trans (large _ htk) (Nat.mul_le_mul_left 3 hu)
  rw [Nat.mul_left_comm 2 t k, Nat.mul_left_comm 3 t] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < t by unfold t; omega)

end GP.Cover

/-! ## Pump -/

/-!
# Cyclic rows and unbounded repetition

A row test sees only the preceding, current and following masks. The three
distinguished rows may coincide. Distances count steps from one marked row
to the next, so a distance of six leaves five intervening rows.
-/

namespace GP

abbrev RowTest := Nat → Nat → Nat → Bool

def atRow (test : RowTest) (F : Int → Nat) (r : Int) : Prop :=
  test (F (r-1)) (F r) (F (r+1)) = true

def cycleRows (n : Nat) (f : Int → Nat) (r : Int) : Nat :=
  f (r % (n : Int))

def rowCheck (test : RowTest) (F : Int → Nat) (r : Int) : Bool :=
  test (F (r-1)) (F r) (F (r+1))

def repeatCheck (F : Int → Nat) (start gap : Nat) : Bool :=
  gap != 6 || [2,3,4].any fun d : Nat =>
    let r : Int := (start : Int) + d
    F (r-1) == F r && F (r+1) == F r

/-- Verify a literal row table, including an expansible site in each capped gap.
The site is sought independently of any suggested repeat index. -/
def verifyRows (good first second third : RowTest) (live : Nat → Bool)
    (x y z : Nat) (m : List Nat) : Bool :=
  let n := x+y+z
  let F := cycleRows n fun r => m[r.toNat]?.getD 0
  m.length == n &&
  (List.range n).all (fun i => rowCheck good F i) &&
  (List.range n).any (fun i => live (F i)) &&
  rowCheck first F 0 &&
  rowCheck second F x &&
  rowCheck third F (x+y : Nat) &&
  repeatCheck F 0 x &&
  repeatCheck F x y &&
  repeatCheck F (x+y) z

def periodicRows (n : Nat) (F : Int → Nat) : Prop :=
  ∀ i t : Int, F (i + t * (n : Int)) = F i

private theorem cycle_periodic (n : Nat) (f : Int → Nat) :
    periodicRows n (cycleRows n f) := by
  intro i t
  simp only [cycleRows, Int.add_mul_emod_self_right]

private structure SoundRows (good : RowTest) (live : Nat → Bool)
    (n : Nat) (F : Int → Nat) : Prop where
  per : periodicRows n F
  all : ∀ i : Int, 0 ≤ i → i < n → atRow good F i
  some : ∃ i : Int, 0 ≤ i ∧ i < n ∧ live (F i) = true

private theorem SoundRows.everywhere {good : RowTest} {live : Nat → Bool}
    {n : Nat} {F : Int → Nat} (h : SoundRows good live n F) (hn : 0 < n) :
    ∀ i : Int, atRow good F i := by
  intro i
  have lift (d : Int) : F (i % n + d) = F (i + d) := by
    have e : i % n + d + i / n * n = i + d := by
      have := Int.emod_add_ediv_mul i n
      omega
    exact (h.per (i % n + d) (i / n)).symm.trans (congrArg F e)
  have p := h.all (i % n) (Int.emod_nonneg i (by omega))
    (Int.emod_lt_of_pos i (by omega))
  unfold atRow at p ⊢
  have mid : F (i % n) = F i := by simpa using lift 0
  rw [Int.sub_eq_add_neg, lift (-1), mid, lift 1] at p
  rw [Int.sub_eq_add_neg]
  exact p

/- A repeat site sits strictly inside the unused part of a gap. -/
def level : RowTest := fun a b d => a == b && d == b

def Repeatable (F : Int → Nat) (start gap : Nat) : Prop :=
  gap = 6 → ∃ p : Int, (start : Int) + 2 ≤ p ∧ p ≤ (start : Int) + 4 ∧
    atRow level F p

private theorem get_repeat {F : Int → Nat} {s g : Nat}
    (h : repeatCheck F s g = true) : Repeatable F s g := by
  intro e
  simp only [repeatCheck, e, bne_self_eq_false, Bool.false_or,
    List.any_eq_true] at h
  obtain ⟨d,hd,ok⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  exact ⟨(s : Int) + d, by omega, by omega, ok⟩

/- Insert h copies at p. The map below collapses the interval [p,p+h] to p. -/
def squeeze (p : Int) (h : Nat) (r : Int) : Int :=
  if r ≤ p then r else if r ≤ p + h then p else r - h

private theorem squeeze_step {F : Int → Nat} {p : Int} (hp : atRow level F p)
    (h : Nat) (r d : Int) (hd : d = -1 ∨ d = 1) :
    F (squeeze p h (r + d)) = F (squeeze p h r + d) := by
  simp only [atRow, level, Bool.and_eq_true, beq_iff_eq] at hp
  have e : squeeze p h (r + d) = squeeze p h r + d ∨
      (squeeze p h (r + d) = p ∧ squeeze p h r + d = p - 1) ∨
      (squeeze p h (r + d) = p ∧ squeeze p h r + d = p + 1) := by
    unfold squeeze
    (repeat' split) <;> omega
  rcases e with eq | ⟨a,b⟩ | ⟨a,b⟩
  · rw [eq]
  · rw [a,b,hp.1]
  · rw [a,b,hp.2]

def insertRows (n h : Nat) (p : Int) (F : Int → Nat) : Int → Nat :=
  cycleRows (n+h) fun i => F (squeeze p h i)

/-- The periodic extension agrees with the local collapse even across the seam. -/
private theorem insert_near {n : Nat} {p : Int} {F : Int → Nat}
    (hper : periodicRows n F) (lo : 0 < p) (hi : p + 1 < n) (h : Nat)
    (i : Int) (l : -1 ≤ i) (u : i ≤ (↑(n+h : Nat) : Int)) :
    insertRows n h p F i = F (squeeze p h i) := by
  simp only [insertRows, cycleRows]
  by_cases hn : i < 0
  · rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    have e : squeeze p h (i + ↑(n+h : Nat)) = i + 1 * n := by
      rw [Int.one_mul]
      unfold squeeze
      (repeat' split) <;> omega
    rw [e, hper, show squeeze p h i = i by unfold squeeze; split <;> omega]
  by_cases ht : i = ↑(n+h : Nat)
  · subst i
    rw [Int.emod_self]
    have e : squeeze p h ↑(n+h : Nat) = 0 + 1 * (n : Int) := by
      rw [Int.one_mul]
      unfold squeeze
      (repeat' split) <;> omega
    rw [e, hper, show squeeze p h 0 = 0 by unfold squeeze; split <;> omega]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private theorem insert_at {n : Nat} {p : Int} {F : Int → Nat}
    (hper : periodicRows n F) (lo : 0 < p) (hi : p + 1 < n) (hp : atRow level F p)
    (h : Nat) (test : RowTest) (r : Int) (l : 0 ≤ r) (u : r < ↑(n+h : Nat))
    (ok : atRow test F (squeeze p h r)) : atRow test (insertRows n h p F) r := by
  unfold atRow
  rw [insert_near hper lo hi h (r-1) (by omega) (by omega),
    insert_near hper lo hi h r (by omega) (by omega),
    insert_near hper lo hi h (r+1) (by omega) (by omega)]
  rw [Int.sub_eq_add_neg, squeeze_step hp h r (-1) (Or.inl rfl),
    squeeze_step hp h r 1 (Or.inr rfl)]
  simpa only [atRow, Int.sub_eq_add_neg] using ok

private theorem insert_sound {good : RowTest} {live : Nat → Bool}
    {n : Nat} {p : Int} {F : Int → Nat}
    (s : SoundRows good live n F) (lo : 0 < p) (hi : p + 1 < n)
    (hp : atRow level F p) (h : Nat) :
    SoundRows good live (n+h) (insertRows n h p F) := by
  refine ⟨cycle_periodic _ _, ?_, ?_⟩
  · intro r l u
    apply insert_at s.per lo hi hp h good r l u
    exact s.everywhere (by omega) _
  · obtain ⟨i,l,u,ok⟩ := s.some
    let j := if i ≤ p then i else i + h
    have lj : 0 ≤ j := by unfold j; split <;> omega
    have uj : j < ↑(n+h : Nat) := by unfold j; split <;> omega
    have eq : squeeze p h j = i := by
      unfold squeeze j
      (repeat' split) <;> omega
    refine ⟨j,lj,uj,?_⟩
    rw [insert_near s.per lo hi h j (by omega) (by omega),eq]
    exact ok

/-- Extending a gap preserves all tests up to its left endpoint and
shifts all tests from its right endpoint by the same number of rows. -/
private theorem extend_gap {good : RowTest} {live : Nat → Bool}
    {n b g : Nat} {F : Int → Nat}
    (s : SoundRows good live n F) (hr : Repeatable F b g) (endpt : b+g ≤ n)
    (h : Nat) (cap : h > 0 → g = 6) :
    ∃ G : Int → Nat, SoundRows good live (n+h) G ∧
      (∀ test : RowTest, ∀ i : Int, 0 ≤ i → i ≤ b → atRow test F i → atRow test G i) ∧
      (∀ test : RowTest, ∀ i : Int, ↑(b+g : Nat) ≤ i → i < n →
        atRow test F i → atRow test G (i+h)) := by
  by_cases zero : h = 0
  · subst h
    refine ⟨F,s,fun _ _ _ _ ok => ok,?_⟩
    intro test i _ _ ok
    simpa using ok
  have eg := cap (by omega)
  obtain ⟨p,lp,up,hp⟩ := hr eg
  have lo : 0 < p := by omega
  have hi : p+1 < n := by omega
  refine ⟨insertRows n h p F,insert_sound s lo hi hp h,?_,?_⟩
  · intro test i l u ok
    apply insert_at s.per lo hi hp h test i l (by omega)
    rw [show squeeze p h i = i by unfold squeeze; split <;> omega]
    exact ok
  · intro test i l u ok
    apply insert_at s.per lo hi hp h test (i+h) (by omega) (by omega)
    rw [show squeeze p h (i+h) = i by unfold squeeze; (repeat' split) <;> omega]
    exact ok

private theorem earlier_gap {F G : Int → Nat} {b g t : Nat}
    (hr : Repeatable F b g) (he : b+g ≤ t)
    (keep : ∀ test : RowTest, ∀ i : Int, 0 ≤ i → i ≤ t →
      atRow test F i → atRow test G i) : Repeatable G b g := by
  intro e
  obtain ⟨p,l,u,hp⟩ := hr e
  exact ⟨p,l,u,keep level p (by omega) (by omega) hp⟩

private theorem decode_rows {good first second third : RowTest} {live : Nat → Bool}
    {x y z : Nat} {m : List Nat}
    (cert : verifyRows good first second third live x y z m = true) :
    ∃ F : Int → Nat, SoundRows good live (x+y+z) F ∧
      atRow first F 0 ∧ atRow second F x ∧ atRow third F (x+y : Nat) ∧
      Repeatable F 0 x ∧ Repeatable F x y ∧ Repeatable F (x+y) z := by
  let n := x+y+z
  let F := cycleRows n fun r => m[r.toNat]?.getD 0
  simp only [verifyRows, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,all⟩,some⟩,one⟩,two⟩,three⟩,rx⟩,ry⟩,rz⟩ := cert
  refine ⟨F, ⟨cycle_periodic _ _, ?_, ?_⟩, one, two, three, get_repeat rx,
    get_repeat ry, get_repeat rz⟩
  · intro i l u
    rw [← Int.toNat_of_nonneg l]
    exact all i.toNat (by omega)
  · obtain ⟨i,hi,ok⟩ := some
    exact ⟨i,by omega,by omega,ok⟩

/-- A check on three capped distances suffices for arbitrary original distances.
The last gap is positive because the final distinguished row precedes the seam.
We insert in reverse order, preserving every site still needed to the left. -/
theorem pumpRows (good first second third : RowTest) (live : Nat → Bool)
    (x y z : Nat) (hz : 0 < z) (hc : 5 ≤ x+y+z) (m : List Nat)
    (cert : verifyRows good first second third live (min x 6) (min y 6) (min z 6) m = true) :
    ∃ F : Int → Nat, (∀ i t : Int, F (i + t * (↑(x+y+z : Nat) : Int)) = F i) ∧
      (∀ i : Int, atRow good F i) ∧ (∃ i : Int, live (F i) = true) ∧
      atRow first F 0 ∧ atRow second F x ∧ atRow third F (x+y : Nat) := by
  obtain ⟨F,s,a,b,c,rx,ry,rz⟩ := decode_rows cert
  obtain ⟨G,sg,leftG,_⟩ := extend_gap s rz (Nat.le_refl _) (z-6) (by omega)
  have xG := earlier_gap rx (by show 0+min x 6 ≤ min x 6 + min y 6; omega) leftG
  have yG := earlier_gap ry (Nat.le_refl _) leftG
  obtain ⟨H,sh,leftH,rightH⟩ := extend_gap sg yG (by omega) (y-6) (by omega)
  have xH := earlier_gap xG (by show 0+min x 6 ≤ min x 6; omega) leftH
  obtain ⟨J,sj,leftJ,rightJ⟩ := extend_gap sh xH (by omega) (x-6) (by omega)
  rw [show min x 6 + min y 6 + min z 6 + (z-6) + (y-6) + (x-6) = x+y+z by omega] at sj
  obtain ⟨i,_,_,ok⟩ := sj.some
  refine ⟨J,sj.per,sj.everywhere (by omega),⟨i,ok⟩,?_,?_,?_⟩
  · exact leftJ _ _ (by omega) (by omega)
      (leftH _ _ (by omega) (by omega) (leftG _ _ (by omega) (by omega) a))
  · have bt := rightJ _ _ (by omega) (by omega)
      (leftH _ _ (by omega) (by omega) (leftG _ _ (by omega) (by omega) b))
    rw [show (↑(min x 6) : Int) + ↑(x-6 : Nat) = ↑x by omega] at bt
    exact bt
  · have ct := rightJ _ _ (by omega) (by omega)
      (rightH _ _ (by omega) (by omega) (leftG _ _ (by omega) (by omega) c))
    rw [show (↑(min x 6 + min y 6 : Nat) : Int) + ↑(y-6 : Nat) + ↑(x-6 : Nat) =
      ↑(x+y : Nat) by omega] at ct
    exact ct

end GP

/-! ## Local -/

namespace GP

/-- Two tracks per column, low w bits outer. Outside the strip both tracks vanish. -/
def cell (w m : Nat) (j : Int) (b : Bool) : Bool :=
  if 0 ≤ j ∧ j < (w : Int) then
    ((m >>> (j.toNat + if b then w else 0)) % 2 == 1)
  else false

/-- At a missing cell, every pair of absent neighbours entails absence of the third. -/
def stable (v s l r : Bool) : Bool :=
  v || ((s && l) || (s && r) || (l && r) || (!s && !l && !r))

def mark (w : Nat) (j : Int) (b : Bool) (a m d : Nat) : Bool :=
  stable (cell w m j b) (cell w m j (!b))
    (cell w (if b then a else m) (left j b) b)
    (cell w (if b then d else m) (right j b) b)

/-- Local fort condition and the two boundary exclusions. -/
def good (w : Nat) : RowTest := fun a m d =>
  !cell w m 0 false && !cell w m ((w : Int)-1) false &&
  (List.range w).all fun j => mark w j false a m d && mark w j true a m d

def live (w m : Nat) : Bool :=
  (List.range w).any fun j => cell w m j false || cell w m j true

/-- The four cells initially observed by a proposed seed all miss the fort. -/
def avoid (w : Nat) (j : Int) (b : Bool) : RowTest := fun a m d =>
  !cell w m j b && !cell w m j (!b) &&
  !cell w (if b then a else m) (left j b) b &&
  !cell w (if b then d else m) (right j b) b

def avoid3 : RowTest := fun a m d =>
  avoid 3 0 false a m d && avoid 3 1 false a m d &&
  avoid 3 2 false a m d && avoid 3 1 true a m d

/-- The second flag in B records which of the last two seed rows comes first. -/
inductive Plan where
  | short
  | pair (u : Bool)
  | three (v rev : Bool)

def Plan.width : Plan → Nat
  | .short => 3
  | .pair _ => 5
  | .three .. => 7

def Plan.first : Plan → RowTest
  | .short => avoid3
  | .pair u => avoid 5 1 u
  | .three .. => avoid 7 2 true

def Plan.second : Plan → RowTest
  | .short => avoid3
  | .pair _ => avoid 5 2 true
  | .three v rev => if rev then avoid 7 4 true else avoid 7 3 v

def Plan.third : Plan → RowTest
  | .short => avoid3
  | .pair _ => avoid 5 2 true
  | .three v rev => if rev then avoid 7 3 v else avoid 7 4 true

def Plan.allowed (p : Plan) (x y : Nat) : Bool :=
  match p with
  | .short => x == 0 && y == 0
  | .pair _ => y == 0
  | .three _ rev => !rev || y != 0

def checkCase (p : Plan) (x y z : Nat) (ms : List Nat) : Bool :=
  verifyRows (good p.width) p.first p.second p.third (live p.width) x y z ms

abbrev Block := List (List (List Nat))

def checkBlock (p : Plan) (x : Nat) (ms : Block) : Bool :=
  (List.range 7).all fun y => (List.range 7).all fun z =>
    !(p.allowed x y && 0 < z && 5 ≤ x+y+z) ||
    checkCase p x y z ((ms[y]?.getD [])[z]?.getD [])

end GP

/-! ## Geometry -/

/-! # From row masks to a fort on the entire lifted graph

Each cell has a spoke neighbour and two neighbours in its own layer. A
nonempty fort survives if no seed or seed neighbour lies in it. For a finite
strip, the two omitted boundary tracks make the same argument work for every
cell outside the strip. Horizontal reflection exchanges two neighbour slots.
-/

namespace GP

abbrev GridMask := Int → Int → Bool → Bool

/-- Apply a local test to a grid cell, its spoke, and its two layer neighbours. -/
def around (test : Bool → Bool → Bool → Bool → Bool) (M : GridMask)
    (j r : Int) (b : Bool) : Bool :=
  test (M j r b) (M j r (!b)) (M (left j b) (down r b) b)
    (M (right j b) (up r b) b)

/-- A fort consists of at least one cell. Each outside cell must have
either zero or at least two neighbours inside. -/
structure GridFort (M : GridMask) : Prop where
  nonempty : ∃ j r b, M j r b = true
  localTest : ∀ j r b, around stable M j r b = true

/-- The closed neighbourhood of a seed misses the indicated cells. -/
def blank (v s l t : Bool) : Bool := !v && !s && !l && !t

/-- Induction on the observation rules excludes a first force into the fort. -/
theorem grid_fort_obstruction {c k : Nat} {S : Seeds} {M : GridMask}
    (pd : GridPD c k S) (fort : GridFort M)
    (miss : ∀ j r b, seedAt c k S j r b → around blank M j r b = true) : False := by
  simp only [around, blank, Bool.and_eq_true, Bool.not_eq_true'] at miss
  have empty (j r : Int) (b : Bool) (h : Seen c k S j r b) : M j r b = false := by
    induction h with
    | start hs => exact (miss _ _ _ hs).1.1.1
    | spoke hs => exact (miss _ _ _ hs).1.1.2
    | prev hs => exact (miss _ _ _ hs).1.2
    | next hs => exact (miss _ _ _ hs).2
    | @forceS j r b _ _ _ h₀ hl hr =>
      have ht := fort.localTest j r b
      simpa [around, stable, h₀, hl, hr] using ht
    | @forceL j r b _ _ _ h₀ hs hr =>
      have ht := fort.localTest j r b
      simpa [around, stable, h₀, hs, hr] using ht
    | @forceR j r b _ _ _ h₀ hs hl =>
      have ht := fort.localTest j r b
      simpa [around, stable, h₀, hs, hl] using ht
  obtain ⟨j,r,b,h⟩ := fort.nonempty
  have := empty j r b (pd j r b)
  simp [h] at this

def stamp (w : Nat) (F : Int → Nat) : GridMask :=
  fun j r b => cell w (F r) j b

def orient (M : GridMask) (i r₀ : Int) (rev : Bool) : GridMask :=
  fun j r b => M (if rev then i - j else j - i) (r - r₀) b

/-- Horizontal reflection swaps the left and right neighbours on the outer
layer only. Tests symmetric in those slots commute with this transformation. -/
private theorem orient_around (test : Bool → Bool → Bool → Bool → Bool)
    (sym : ∀ v s l t, test v s l t = test v s t l)
    (M : GridMask) (i r₀ : Int) (rev : Bool) (j r : Int) (b : Bool) :
    around test (orient M i r₀ rev) j r b =
      around test M (if rev then i - j else j - i) (r - r₀) b := by
  cases b <;> cases rev <;>
    simp +arith only [around, orient, left, right, down, up, Bool.false_eq_true,
      ↓reduceIte]
  all_goals first | rfl | apply sym

private theorem exterior {w : Nat} {F : Int → Nat} (j r : Int) (b : Bool)
    (ok : atRow (good w) F r) (out : ¬(0 ≤ j ∧ j < (w : Int))) :
    atRow (avoid w j b) F r := by
  simp only [atRow, good, Bool.and_eq_true, Bool.not_eq_true'] at ok
  have outside (m : Nat) (t : Bool) : cell w m j t = false := by
    simp [cell, out]
  cases b with
  | true => simp [atRow, avoid, left, right, outside]
  | false =>
    have hl : cell w (F r) (j - 1) false = false := by
      by_cases boundary : j - 1 = (w : Int) - 1
      · rw [boundary]; exact ok.1.2
      have h : ¬ (0 ≤ j - 1 ∧ j - 1 < (w : Int)) := by omega
      simp only [cell, if_neg h] <;> simp
    have hr : cell w (F r) (j + 1) false = false := by
      by_cases boundary : j + 1 = 0
      · rw [boundary]; exact ok.1.1
      have h : ¬ (0 ≤ j + 1 ∧ j + 1 < (w : Int)) := by omega
      simp [cell, h]
    simp [atRow, avoid, left, right, outside, hl, hr]

private theorem strip_stable {w : Nat} {F : Int → Nat} (j r : Int) (b : Bool)
    (ok : atRow (good w) F r) :
    around stable (stamp w F) j r b = true := by
  by_cases inside : 0 ≤ j ∧ j < (w : Int)
  · simp only [atRow, good, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
    have hm := ok.2 j.toNat (by omega)
    rw [Int.toNat_of_nonneg inside.1] at hm
    cases b
    · exact hm.1
    · exact hm.2
  · have h := exterior j r b ok inside
    have clear : ∀ v s l t, blank v s l t = true → stable v s l t = true := by decide
    apply clear
    cases b <;> exact h

/-- Place a nonempty certified strip at any horizontal and vertical offset,
possibly reflected. Avoidance needs checking only at seeds inside the strip.
No distinctness of the projected columns is required. -/
theorem strip_obstruction {c k w : Nat} {S : Seeds} (pd : GridPD c k S)
    (i r₀ : Int) (rev : Bool) (F : Int → Nat)
    (ok : ∀ r, atRow (good w) F r) (ne : ∃ r, live w (F r) = true)
    (miss : ∀ (j r : Int) (b : Bool), 0 ≤ j → j < (w : Int) →
      seedAt c k S (if rev then i - j else i + j) r b →
      atRow (avoid w j b) F (r - r₀)) : False := by
  apply grid_fort_obstruction (M := orient (stamp w F) i r₀ rev) pd
  · constructor
    · obtain ⟨r, hr⟩ := ne
      simp only [live, List.any_eq_true, Bool.or_eq_true] at hr
      obtain ⟨j, _, hj⟩ := hr
      refine ⟨if rev then i - j else i + j, r + r₀, ?_⟩
      have e : (if rev then i - (if rev then i - j else i + j)
          else (if rev then i - j else i + j) - i) = (j : Int) := by
        cases rev <;> simp <;> omega
      simp only [orient, stamp, e, Int.add_sub_cancel]
      rcases hj with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · intro j r b
      rw [orient_around stable (by decide)]
      exact strip_stable _ _ _ (ok _)
  · intro j r b hs
    rw [orient_around blank (by decide)]
    let t := if rev then i - j else j - i
    have h : atRow (avoid w t b) F (r - r₀) := by
      by_cases inside : 0 ≤ t ∧ t < (w : Int)
      · apply miss t r b inside.1 inside.2
        have e : (if rev then i - t else i + t) = j := by
          unfold t
          cases rev <;> simp <;> omega
        rwa [e]
      · exact exterior _ _ _ (ok _) inside
    cases b <;> exact h

end GP

/-! ## Projection -/

/-! # Projecting a grid fort to the finite graph

A fort on the integer grid need not be periodic in either coordinate.
Its image in the finite graph is still a fort. Distinct neighbors of any
one lift project to distinct neighbors, even when the complete strip
has repeated column indices modulo k.
-/
namespace GP

variable {c k : Nat} {hn : 0 < c*k} {M : GridMask}

/-- The full image of all marked grid cells, with coincident images identified. -/
def projectedMask (hn : 0 < c*k) (M : GridMask) (x : Vertex (c*k)) : Prop :=
  ∃ j r b, M j r b = true ∧ project hn j r b = x

/-- If x has a marked neighbor downstairs, at least one lift of x has
    a marked neighbor upstairs. Lift the edge from its marked endpoint. -/
private theorem lift_marked_edge {x y : Vertex (c*k)}
    (hy : projectedMask hn M y) (ha : Adj k y x) :
    ∃ j r b, project hn j r b = x ∧
      (M j r (!b) = true ∨ M (left j b) (down r b) b = true ∨
        M (right j b) (up r b) b = true) := by
  obtain ⟨j,r,b,hb,rfl⟩ := hy
  rcases (project_adj hn j r b x).mp ha with rfl | rfl | rfl
  · exact ⟨j,r,!b,rfl,.inl (by simpa only [Bool.not_not] using hb)⟩
  · refine ⟨left j b,down r b,b,rfl,.inr (.inr ?_)⟩
    cases b <;> simpa [left, right, down, up] using hb
  · refine ⟨right j b,up r b,b,rfl,.inr (.inl ?_)⟩
    cases b <;> simpa [left, right, down, up] using hb

private theorem two_marks : ∀ s l r : Bool, stable false s l r = true →
    (s = true ∨ l = true ∨ r = true) →
    (s = true ∧ l = true) ∨ (s = true ∧ r = true) ∨ (l = true ∧ r = true) := by
  decide

/-- Of two distinct neighbors in a set, at least one differs from y. -/
private theorem second_neighbor {F : Vertex (c*k) → Prop} {x a b : Vertex (c*k)}
    (y : Vertex (c*k)) (ha : Adj k x a ∧ F a) (hb : Adj k x b ∧ F b) (hne : a ≠ b) :
    ∃ z, Adj k x z ∧ z ≠ y ∧ F z := by
  by_cases e : a = y
  · subst y
    exact ⟨b,hb.1,Ne.symm hne,hb.2⟩
  · exact ⟨a,ha.1,e,ha.2⟩

/-- Any grid fort projects to a nonempty fort in P(ck,k). -/
theorem project_fort (hc : 5 ≤ c) (hk : 2 ≤ k) (hn : 0 < c*k)
    (hf : GridFort M) : FiniteFort k (projectedMask hn M) := by
  constructor
  · obtain ⟨j,r,b,h⟩ := hf.nonempty
    exact ⟨_,j,r,b,h,rfl⟩
  intro x hx y ha hy
  obtain ⟨j,r,b,rfl,marked⟩ := lift_marked_edge hy (adj_symm ha)
  have he : M j r b = false := Bool.eq_false_iff.mpr (fun h => hx ⟨j,r,b,h,rfl⟩)
  have hs := hf.localTest j r b
  rw [around, he] at hs
  have spoke (h : M j r (!b) = true) :
      Adj k (project hn j r b) (project hn j r (!b)) ∧
        projectedMask hn M (project hn j r (!b)) :=
    ⟨(project_adj _ _ _ _ _).mpr (.inl rfl), j,r,!b,h,rfl⟩
  have prev (h : M (left j b) (down r b) b = true) :
      Adj k (project hn j r b) (project hn (left j b) (down r b) b) ∧
        projectedMask hn M (project hn (left j b) (down r b) b) :=
    ⟨(project_adj _ _ _ _ _).mpr (.inr (.inl rfl)), _,_,_,h,rfl⟩
  have next (h : M (right j b) (up r b) b = true) :
      Adj k (project hn j r b) (project hn (right j b) (up r b) b) ∧
        projectedMask hn M (project hn (right j b) (up r b) b) :=
    ⟨(project_adj _ _ _ _ _).mpr (.inr (.inr rfl)), _,_,_,h,rfl⟩
  rcases two_marks _ _ _ hs marked with ⟨s,l⟩ | ⟨s,t⟩ | ⟨l,t⟩
  · exact second_neighbor y (spoke s) (prev l) (project_layers _ _ _ _ _ _)
  · exact second_neighbor y (spoke s) (next t) (project_layers _ _ _ _ _ _)
  · exact second_neighbor y (prev l) (next t) (project_apart hn hk hc _ _ _)

private theorem hit_test : ∀ v s l r : Bool, blank v s l r = false ↔
    v = true ∨ s = true ∨ l = true ∨ r = true := by decide

/-- The image of the grid closed neighborhood is exactly the finite
    closed neighborhood of the image. -/
theorem project_closed_iff (x : Vertex (c*k)) :
    (projectedMask hn M x ∨ ∃ y, projectedMask hn M y ∧ Adj k y x) ↔
      ∃ j r b, project hn j r b = x ∧ around blank M j r b = false := by
  constructor
  · rintro (⟨j,r,b,h,e⟩ | ⟨y,hy,ha⟩)
    · exact ⟨j,r,b,e,(hit_test _ _ _ _).mpr (.inl h)⟩
    · obtain ⟨j,r,b,e,h⟩ := lift_marked_edge hy ha
      exact ⟨j,r,b,e,(hit_test _ _ _ _).mpr (.inr h)⟩
  · rintro ⟨j,r,b,rfl,h⟩
    rcases (hit_test _ _ _ _).mp h with h | h | h | h
    · exact .inl ⟨j,r,b,h,rfl⟩
    · exact .inr ⟨_,⟨_,_,_,h,rfl⟩,adj_symm ((project_adj _ _ _ _ _).mpr (.inl rfl))⟩
    · exact .inr ⟨_,⟨_,_,_,h,rfl⟩,adj_symm ((project_adj _ _ _ _ _).mpr (.inr (.inl rfl)))⟩
    · exact .inr ⟨_,⟨_,_,_,h,rfl⟩,adj_symm ((project_adj _ _ _ _ _).mpr (.inr (.inr rfl)))⟩

variable {S : List (Vertex (c*k))}

/-- If a seed meets the projected fort's closed neighborhood, there is
    a lift of that very seed meeting the grid fort's closed neighborhood. -/
theorem project_seed_hit {x : Vertex (c*k)} (hx : x ∈ S)
    (hit : projectedMask hn M x ∨ ∃ y, projectedMask hn M y ∧ Adj k y x) :
    ∃ j r b, project hn j r b = x ∧ seedAt c k (seedRepresentatives S) j r b ∧
      around blank M j r b = false := by
  obtain ⟨j,r,b,rfl,h⟩ := (project_closed_iff _).mp hit
  refine ⟨j,r,b,rfl,?_,h⟩
  let i := j + r * (k : Int)
  let t := i / ((c*k : Nat) : Int)
  refine ⟨(_, b), List.mem_map.mpr ⟨_, hx, rfl⟩, rfl, t, ?_⟩
  change i = ((vertexAt hn i b).1.val : Int) + t * (c : Int) * k
  rw [vertexAt_val, Int.mul_assoc, ← Int.natCast_mul, Int.mul_comm t]
  exact (Int.emod_add_mul_ediv i _).symm

/-- Thus every grid obstruction supplies a literal finite fort separating
    the proposed seeds, with no width restriction on k. -/
theorem projected_obstruction (hc : 5 ≤ c) (hk : 2 ≤ k) (hn : 0 < c*k)
    (hf : GridFort M)
    (miss : ∀ j r b, seedAt c k (seedRepresentatives S) j r b →
      around blank M j r b = true) :
    FiniteFort k (projectedMask hn M) ∧
      ¬ (∃ x ∈ S, projectedMask hn M x ∨ ∃ y, projectedMask hn M y ∧ Adj k y x) := by
  refine ⟨project_fort hc hk hn hf, ?_⟩
  rintro ⟨x,hx,hit⟩
  obtain ⟨j,r,b,_,hs,h⟩ := project_seed_hit hx hit
  rw [miss _ _ _ hs] at h
  contradiction

end GP

/-! ## Ledger -/

/-! Literal row masks, grouped by plan and first distance.
Each line of the inner list is indexed by the second distance,
and each entry on it by the final distance. Empty entries are padding. -/

namespace GP

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def masks0_0 : Block := [
  [[],[],[],[],[],[0,42,58,58,42],[0,42,58,58,58,42]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_0 : checkBlock (.short) 0 masks0_0 = true := by decide +kernel

def masks0_1 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_1 : checkBlock (.short) 1 masks0_1 = true := by decide +kernel

def masks0_2 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_2 : checkBlock (.short) 2 masks0_2 = true := by decide +kernel

def masks0_3 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_3 : checkBlock (.short) 3 masks0_3 = true := by decide +kernel

def masks0_4 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_4 : checkBlock (.short) 4 masks0_4 = true := by decide +kernel

def masks0_5 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_5 : checkBlock (.short) 5 masks0_5 = true := by decide +kernel

def masks0_6 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block0_6 : checkBlock (.short) 6 masks0_6 = true := by decide +kernel

def masks1_0 : Block := [
  [[],[],[],[],[],[0,878,1006,1006,878],[0,878,1006,1006,1006,878]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_0 : checkBlock (.pair false) 0 masks1_0 = true := by decide +kernel

def masks1_1 : Block := [
  [[],[],[],[],[0,874,878,1006,878],[0,874,878,1006,1006,878],[0,874,878,1006,1006,1006,878]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_1 : checkBlock (.pair false) 1 masks1_1 = true := by decide +kernel

def masks1_2 : Block := [
  [[],[],[],[904,878,874,878,1006],[904,878,874,878,1006,1006],[904,878,874,878,1006,1006,1006],[904,878,874,878,1006,1006,1006,1006]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_2 : checkBlock (.pair false) 2 masks1_2 = true := by decide +kernel

def masks1_3 : Block := [
  [[],[],[904,1006,878,874,878],[904,1006,878,874,878,1006],[904,1006,878,874,878,1006,1006],[904,1006,878,874,878,1006,1006,1006],[904,1006,878,874,878,1006,1006,1006,1006]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_3 : checkBlock (.pair false) 3 masks1_3 = true := by decide +kernel

def masks1_4 : Block := [
  [[],[0,878,1006,878,874],[904,1006,1006,878,874,878],[904,1006,1006,878,874,878,1006],[904,1006,1006,878,874,878,1006,1006],[904,1006,1006,878,874,878,1006,1006,1006],[904,1006,1006,878,874,878,1006,1006,1006,1006]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_4 : checkBlock (.pair false) 4 masks1_4 = true := by decide +kernel

def masks1_5 : Block := [
  [[],[0,878,1006,1006,878,874],[904,1006,1006,1006,878,874,878],[904,1006,1006,1006,878,874,878,1006],[904,1006,1006,1006,878,874,878,1006,1006],[904,1006,1006,1006,878,874,878,1006,1006,1006],[904,1006,1006,1006,878,874,878,1006,1006,1006,1006]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_5 : checkBlock (.pair false) 5 masks1_5 = true := by decide +kernel

def masks1_6 : Block := [
  [[],[0,878,1006,1006,1006,878,874],[904,1006,1006,1006,1006,878,874,878],[904,1006,1006,1006,1006,878,874,878,1006],[904,1006,1006,1006,1006,878,874,878,1006,1006],[904,1006,1006,1006,1006,878,874,878,1006,1006,1006],[904,1006,1006,1006,1006,878,874,878,1006,1006,1006,1006]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block1_6 : checkBlock (.pair false) 6 masks1_6 = true := by decide +kernel

def masks2_0 : Block := [
  [[],[],[],[],[],[0,814,1006,1006,814],[0,814,1006,1006,1006,814]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_0 : checkBlock (.pair true) 0 masks2_0 = true := by decide +kernel

def masks2_1 : Block := [
  [[],[],[],[],[0,810,878,1006,814],[0,810,878,1006,1006,814],[0,810,878,1006,1006,1006,814]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_1 : checkBlock (.pair true) 1 masks2_1 = true := by decide +kernel

def masks2_2 : Block := [
  [[],[],[],[904,814,874,878,942],[904,814,874,878,1006,942],[904,814,874,878,1006,1006,942],[904,814,874,878,1006,1006,1006,942]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_2 : checkBlock (.pair true) 2 masks2_2 = true := by decide +kernel

def masks2_3 : Block := [
  [[],[],[904,942,878,874,814],[904,942,878,874,878,942],[904,942,878,874,878,1006,942],[904,942,878,874,878,1006,1006,942],[904,942,878,874,878,1006,1006,1006,942]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_3 : checkBlock (.pair true) 3 masks2_3 = true := by decide +kernel

def masks2_4 : Block := [
  [[],[0,814,1006,878,810],[904,942,1006,878,874,814],[904,942,1006,878,874,878,942],[904,942,1006,878,874,878,1006,942],[904,942,1006,878,874,878,1006,1006,942],[904,942,1006,878,874,878,1006,1006,1006,942]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_4 : checkBlock (.pair true) 4 masks2_4 = true := by decide +kernel

def masks2_5 : Block := [
  [[],[0,814,1006,1006,878,810],[904,942,1006,1006,878,874,814],[904,942,1006,1006,878,874,878,942],[904,942,1006,1006,878,874,878,1006,942],[904,942,1006,1006,878,874,878,1006,1006,942],[904,942,1006,1006,878,874,878,1006,1006,1006,942]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_5 : checkBlock (.pair true) 5 masks2_5 = true := by decide +kernel

def masks2_6 : Block := [
  [[],[0,814,1006,1006,1006,878,810],[904,942,1006,1006,1006,878,874,814],[904,942,1006,1006,1006,878,874,878,942],[904,942,1006,1006,1006,878,874,878,1006,942],[904,942,1006,1006,1006,878,874,878,1006,1006,942],[904,942,1006,1006,1006,878,874,878,1006,1006,1006,942]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[],[],[]]]
private theorem block2_6 : checkBlock (.pair true) 6 masks2_6 = true := by decide +kernel

def masks3_0 : Block := [
  [[],[],[],[],[],[0,13758,16318,16318,13758],[0,13758,16318,16318,16318,13758]],
  [[],[],[],[],[0,13742,14270,16318,13758],[0,13742,14270,16318,16318,13758],[0,13742,14270,16318,16318,16318,13758]],
  [[],[],[],[14368,13758,14254,14270,15806],[14368,13758,14254,14270,16318,15806],[14368,13758,14254,14270,16318,16318,15806],[14368,13758,14254,14270,16318,16318,16318,15806]],
  [[],[],[14368,15806,14270,14254,13758],[14368,15806,14270,14254,14270,15806],[14368,15806,14270,14254,14270,16318,15806],[14368,15806,14270,14254,14270,16318,16318,15806],[14368,15806,14270,14254,14270,16318,16318,16318,15806]],
  [[],[0,13758,16318,14270,13742],[14368,15806,16318,14270,14254,13758],[14368,15806,16318,14270,14254,14270,15806],[14368,15806,16318,14270,14254,14270,16318,15806],[14368,15806,16318,14270,14254,14270,16318,16318,15806],[14368,15806,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[0,13758,16318,16318,14270,13742],[14368,15806,16318,16318,14270,14254,13758],[14368,15806,16318,16318,14270,14254,14270,15806],[14368,15806,16318,16318,14270,14254,14270,16318,15806],[14368,15806,16318,16318,14270,14254,14270,16318,16318,15806],[14368,15806,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[0,13758,16318,16318,16318,14270,13742],[14368,15806,16318,16318,16318,14270,14254,13758],[14368,15806,16318,16318,16318,14270,14254,14270,15806],[14368,15806,16318,16318,16318,14270,14254,14270,16318,15806],[14368,15806,16318,16318,16318,14270,14254,14270,16318,16318,15806],[14368,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_0 : checkBlock (.three false false) 0 masks3_0 = true := by decide +kernel

def masks3_1 : Block := [
  [[],[],[],[],[13754,0,13758,16318,15806],[13754,0,13758,16318,16318,15806],[13754,0,13758,16318,16318,16318,15806]],
  [[],[],[],[13754,0,13742,14270,15806],[13754,0,13742,14270,16318,15806],[13754,0,13742,14270,16318,16318,15806],[13754,0,13742,14270,16318,16318,16318,15806]],
  [[],[],[15802,14368,13758,14254,13758],[15802,14368,13758,14254,14270,15806],[15802,14368,13758,14254,14270,16318,15806],[15802,14368,13758,14254,14270,16318,16318,15806],[15802,14368,13758,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14368,15806,14270,13742],[15802,14368,15806,14270,14254,13758],[15802,14368,15806,14270,14254,14270,15806],[15802,14368,15806,14270,14254,14270,16318,15806],[15802,14368,15806,14270,14254,14270,16318,16318,15806],[15802,14368,15806,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14368,15806,16318,14270,13742],[15802,14368,15806,16318,14270,14254,13758],[15802,14368,15806,16318,14270,14254,14270,15806],[15802,14368,15806,16318,14270,14254,14270,16318,15806],[15802,14368,15806,16318,14270,14254,14270,16318,16318,15806],[15802,14368,15806,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14368,15806,16318,16318,14270,13742],[15802,14368,15806,16318,16318,14270,14254,13758],[15802,14368,15806,16318,16318,14270,14254,14270,15806],[15802,14368,15806,16318,16318,14270,14254,14270,16318,15806],[15802,14368,15806,16318,16318,14270,14254,14270,16318,16318,15806],[15802,14368,15806,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14368,15806,16318,16318,16318,14270,13742],[15802,14368,15806,16318,16318,16318,14270,14254,13758],[15802,14368,15806,16318,16318,16318,14270,14254,14270,15806],[15802,14368,15806,16318,16318,16318,14270,14254,14270,16318,15806],[15802,14368,15806,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,14368,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_1 : checkBlock (.three false false) 1 masks3_1 = true := by decide +kernel

def masks3_2 : Block := [
  [[],[],[],[15802,13758,898,14270,15806],[15802,13758,898,14270,16318,15806],[15802,13758,898,14270,16318,16318,15806],[15802,13758,898,14270,16318,16318,16318,15806]],
  [[],[],[15802,13758,898,14254,13758],[15802,13758,898,14254,14270,15806],[15802,13758,898,14254,14270,16318,15806],[15802,13758,898,14254,14270,16318,16318,15806],[15802,13758,898,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15266,14270,13742],[15802,15806,15266,14270,14254,13758],[15802,15806,15266,14270,14254,14270,15806],[15802,15806,15266,14270,14254,14270,16318,15806],[15802,15806,15266,14270,14254,14270,16318,16318,15806],[15802,15806,15266,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15266,16318,14270,13742],[15802,15806,15266,16318,14270,14254,13758],[15802,15806,15266,16318,14270,14254,14270,15806],[15802,15806,15266,16318,14270,14254,14270,16318,15806],[15802,15806,15266,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15266,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15266,16318,16318,14270,13742],[15802,15806,15266,16318,16318,14270,14254,13758],[15802,15806,15266,16318,16318,14270,14254,14270,15806],[15802,15806,15266,16318,16318,14270,14254,14270,16318,15806],[15802,15806,15266,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15266,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15266,16318,16318,16318,14270,13742],[15802,15806,15266,16318,16318,16318,14270,14254,13758],[15802,15806,15266,16318,16318,16318,14270,14254,14270,15806],[15802,15806,15266,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,15266,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15266,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15266,16318,16318,16318,16318,14270,13742],[15802,15806,15266,16318,16318,16318,16318,14270,14254,13758],[15802,15806,15266,16318,16318,16318,16318,14270,14254,14270,15806],[15802,15806,15266,16318,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_2 : checkBlock (.three false false) 2 masks3_2 = true := by decide +kernel

def masks3_3 : Block := [
  [[],[],[15802,15806,14270,898,13758],[15802,15806,14270,898,14270,15806],[15802,15806,14270,898,14270,16318,15806],[15802,15806,14270,898,14270,16318,16318,15806],[15802,15806,14270,898,14270,16318,16318,16318,15806]],
  [[],[13754,15806,14270,898,13742],[15802,15806,14270,898,14254,13758],[15802,15806,14270,898,14254,14270,15806],[15802,15806,14270,898,14254,14270,16318,15806],[15802,15806,14270,898,14254,14270,16318,16318,15806],[15802,15806,14270,898,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15266,14270,13742],[15802,15806,16318,15266,14270,14254,13758],[15802,15806,16318,15266,14270,14254,14270,15806],[15802,15806,16318,15266,14270,14254,14270,16318,15806],[15802,15806,16318,15266,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15266,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15266,16318,14270,13742],[15802,15806,16318,15266,16318,14270,14254,13758],[15802,15806,16318,15266,16318,14270,14254,14270,15806],[15802,15806,16318,15266,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15266,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15266,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15266,16318,16318,14270,13742],[15802,15806,16318,15266,16318,16318,14270,14254,13758],[15802,15806,16318,15266,16318,16318,14270,14254,14270,15806],[15802,15806,16318,15266,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15266,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15266,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15266,16318,16318,16318,14270,13742],[15802,15806,16318,15266,16318,16318,16318,14270,14254,13758],[15802,15806,16318,15266,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,15266,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15266,16318,16318,16318,16318,14270,13742],[15802,15806,16318,15266,16318,16318,16318,16318,14270,14254,13758],[15802,15806,16318,15266,16318,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_3 : checkBlock (.three false false) 3 masks3_3 = true := by decide +kernel

def masks3_4 : Block := [
  [[],[13754,15806,16318,13758,0],[15802,15806,16318,14270,898,13758],[15802,15806,16318,14270,898,14270,15806],[15802,15806,16318,14270,898,14270,16318,15806],[15802,15806,16318,14270,898,14270,16318,16318,15806],[15802,15806,16318,14270,898,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,14270,898,13742],[15802,15806,16318,14270,898,14254,13758],[15802,15806,16318,14270,898,14254,14270,15806],[15802,15806,16318,14270,898,14254,14270,16318,15806],[15802,15806,16318,14270,898,14254,14270,16318,16318,15806],[15802,15806,16318,14270,898,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15266,14270,13742],[15802,15806,16318,16318,15266,14270,14254,13758],[15802,15806,16318,16318,15266,14270,14254,14270,15806],[15802,15806,16318,16318,15266,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15266,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15266,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15266,16318,14270,13742],[15802,15806,16318,16318,15266,16318,14270,14254,13758],[15802,15806,16318,16318,15266,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15266,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15266,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15266,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15266,16318,16318,14270,13742],[15802,15806,16318,16318,15266,16318,16318,14270,14254,13758],[15802,15806,16318,16318,15266,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15266,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15266,16318,16318,16318,14270,13742],[15802,15806,16318,16318,15266,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,15266,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15266,16318,16318,16318,16318,14270,13742],[15802,15806,16318,16318,15266,16318,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_4 : checkBlock (.three false false) 4 masks3_4 = true := by decide +kernel

def masks3_5 : Block := [
  [[],[13754,15806,16318,16318,13758,0],[15802,15806,16318,16318,14270,898,13758],[15802,15806,16318,16318,14270,898,14270,15806],[15802,15806,16318,16318,14270,898,14270,16318,15806],[15802,15806,16318,16318,14270,898,14270,16318,16318,15806],[15802,15806,16318,16318,14270,898,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,14270,898,13742],[15802,15806,16318,16318,14270,898,14254,13758],[15802,15806,16318,16318,14270,898,14254,14270,15806],[15802,15806,16318,16318,14270,898,14254,14270,16318,15806],[15802,15806,16318,16318,14270,898,14254,14270,16318,16318,15806],[15802,15806,16318,16318,14270,898,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15266,14270,13742],[15802,15806,16318,16318,16318,15266,14270,14254,13758],[15802,15806,16318,16318,16318,15266,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15266,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15266,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15266,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15266,16318,14270,13742],[15802,15806,16318,16318,16318,15266,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15266,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15266,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15266,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15266,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15266,16318,16318,14270,13742],[15802,15806,16318,16318,16318,15266,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15266,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15266,16318,16318,16318,14270,13742],[15802,15806,16318,16318,16318,15266,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,13742],[15802,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_5 : checkBlock (.three false false) 5 masks3_5 = true := by decide +kernel

def masks3_6 : Block := [
  [[],[13754,15806,16318,16318,16318,13758,0],[15802,15806,16318,16318,16318,14270,898,13758],[15802,15806,16318,16318,16318,14270,898,14270,15806],[15802,15806,16318,16318,16318,14270,898,14270,16318,15806],[15802,15806,16318,16318,16318,14270,898,14270,16318,16318,15806],[15802,15806,16318,16318,16318,14270,898,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,14270,898,13742],[15802,15806,16318,16318,16318,14270,898,14254,13758],[15802,15806,16318,16318,16318,14270,898,14254,14270,15806],[15802,15806,16318,16318,16318,14270,898,14254,14270,16318,15806],[15802,15806,16318,16318,16318,14270,898,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,14270,898,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,16318,15266,14270,13742],[15802,15806,16318,16318,16318,16318,15266,14270,14254,13758],[15802,15806,16318,16318,16318,16318,15266,14270,14254,14270,15806],[15802,15806,16318,16318,16318,16318,15266,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,16318,15266,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,16318,15266,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,16318,15266,16318,14270,13742],[15802,15806,16318,16318,16318,16318,15266,16318,14270,14254,13758],[15802,15806,16318,16318,16318,16318,15266,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,16318,15266,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,16318,15266,16318,16318,14270,13742],[15802,15806,16318,16318,16318,16318,15266,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,16318,15266,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,13742],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,13742],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,16318,15266,16318,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block3_6 : checkBlock (.three false false) 6 masks3_6 = true := by decide +kernel

def masks4_0 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[13738,0,13758,16318,13758],[13738,0,13758,16318,16318,13758],[13738,0,13758,16318,16318,16318,13758]],
  [[],[],[],[13738,13758,15266,16318,13758],[13738,13758,15266,16318,16318,13758],[13738,13758,15266,16318,16318,16318,13758],[13738,13758,15266,16318,16318,16318,16318,13758]],
  [[],[],[13738,13758,16318,15266,13758],[13738,13758,16318,15266,16318,13758],[13738,13758,16318,15266,16318,16318,13758],[13738,13758,16318,15266,16318,16318,16318,13758],[13738,13758,16318,15266,16318,16318,16318,16318,13758]],
  [[],[13738,13758,16318,13758,0],[13738,13758,16318,16318,15266,13758],[13738,13758,16318,16318,15266,16318,13758],[13738,13758,16318,16318,15266,16318,16318,13758],[13738,13758,16318,16318,15266,16318,16318,16318,13758],[13738,13758,16318,16318,15266,16318,16318,16318,16318,13758]],
  [[],[13738,13758,16318,16318,13758,0],[13738,13758,16318,16318,16318,15266,13758],[13738,13758,16318,16318,16318,15266,16318,13758],[13738,13758,16318,16318,16318,15266,16318,16318,13758],[13738,13758,16318,16318,16318,15266,16318,16318,16318,13758],[13738,13758,16318,16318,16318,15266,16318,16318,16318,16318,13758]],
  [[],[13738,13758,16318,16318,16318,13758,0],[13738,13758,16318,16318,16318,16318,15266,13758],[13738,13758,16318,16318,16318,16318,15266,16318,13758],[13738,13758,16318,16318,16318,16318,15266,16318,16318,13758],[13738,13758,16318,16318,16318,16318,15266,16318,16318,16318,13758],[13738,13758,16318,16318,16318,16318,15266,16318,16318,16318,16318,13758]]]
private theorem block4_0 : checkBlock (.three false true) 0 masks4_0 = true := by decide +kernel

def masks4_1 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[13754,13742,898,14270,15806],[13754,13742,898,14270,16318,15806],[13754,13742,898,14270,16318,16318,15806],[13754,13742,898,14270,16318,16318,16318,15806]],
  [[],[],[13754,13742,14270,15266,15806],[13754,13742,14270,15266,16318,15806],[13754,13742,14270,15266,16318,16318,15806],[13754,13742,14270,15266,16318,16318,16318,15806],[13754,13742,14270,15266,16318,16318,16318,16318,15806]],
  [[],[13754,13742,14270,15806,14368],[13754,13742,14270,16318,15266,15806],[13754,13742,14270,16318,15266,16318,15806],[13754,13742,14270,16318,15266,16318,16318,15806],[13754,13742,14270,16318,15266,16318,16318,16318,15806],[13754,13742,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[13754,13742,14270,16318,15806,14368],[13754,13742,14270,16318,16318,15266,15806],[13754,13742,14270,16318,16318,15266,16318,15806],[13754,13742,14270,16318,16318,15266,16318,16318,15806],[13754,13742,14270,16318,16318,15266,16318,16318,16318,15806],[13754,13742,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[13754,13742,14270,16318,16318,15806,14368],[13754,13742,14270,16318,16318,16318,15266,15806],[13754,13742,14270,16318,16318,16318,15266,16318,15806],[13754,13742,14270,16318,16318,16318,15266,16318,16318,15806],[13754,13742,14270,16318,16318,16318,15266,16318,16318,16318,15806],[13754,13742,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[13754,13742,14270,16318,16318,16318,15806,14368],[13754,13742,14270,16318,16318,16318,16318,15266,15806],[13754,13742,14270,16318,16318,16318,16318,15266,16318,15806],[13754,13742,14270,16318,16318,16318,16318,15266,16318,16318,15806],[13754,13742,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[13754,13742,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_1 : checkBlock (.three false true) 1 masks4_1 = true := by decide +kernel

def masks4_2 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[15802,13758,14254,898,13758],[15802,13758,14254,898,14270,15806],[15802,13758,14254,898,14270,16318,15806],[15802,13758,14254,898,14270,16318,16318,15806],[15802,13758,14254,898,14270,16318,16318,16318,15806]],
  [[],[15802,13758,14254,13758,14368],[15802,13758,14254,14270,15266,15806],[15802,13758,14254,14270,15266,16318,15806],[15802,13758,14254,14270,15266,16318,16318,15806],[15802,13758,14254,14270,15266,16318,16318,16318,15806],[15802,13758,14254,14270,15266,16318,16318,16318,16318,15806]],
  [[],[15802,13758,14254,14270,15806,14368],[15802,13758,14254,14270,16318,15266,15806],[15802,13758,14254,14270,16318,15266,16318,15806],[15802,13758,14254,14270,16318,15266,16318,16318,15806],[15802,13758,14254,14270,16318,15266,16318,16318,16318,15806],[15802,13758,14254,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,13758,14254,14270,16318,15806,14368],[15802,13758,14254,14270,16318,16318,15266,15806],[15802,13758,14254,14270,16318,16318,15266,16318,15806],[15802,13758,14254,14270,16318,16318,15266,16318,16318,15806],[15802,13758,14254,14270,16318,16318,15266,16318,16318,16318,15806],[15802,13758,14254,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,13758,14254,14270,16318,16318,15806,14368],[15802,13758,14254,14270,16318,16318,16318,15266,15806],[15802,13758,14254,14270,16318,16318,16318,15266,16318,15806],[15802,13758,14254,14270,16318,16318,16318,15266,16318,16318,15806],[15802,13758,14254,14270,16318,16318,16318,15266,16318,16318,16318,15806],[15802,13758,14254,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,13758,14254,14270,16318,16318,16318,15806,14368],[15802,13758,14254,14270,16318,16318,16318,16318,15266,15806],[15802,13758,14254,14270,16318,16318,16318,16318,15266,16318,15806],[15802,13758,14254,14270,16318,16318,16318,16318,15266,16318,16318,15806],[15802,13758,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[15802,13758,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_2 : checkBlock (.three false true) 2 masks4_2 = true := by decide +kernel

def masks4_3 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[13754,15806,14270,13742,0],[15802,15806,14270,14254,898,13758],[15802,15806,14270,14254,898,14270,15806],[15802,15806,14270,14254,898,14270,16318,15806],[15802,15806,14270,14254,898,14270,16318,16318,15806],[15802,15806,14270,14254,898,14270,16318,16318,16318,15806]],
  [[],[15802,15806,14270,14254,13758,14368],[15802,15806,14270,14254,14270,15266,15806],[15802,15806,14270,14254,14270,15266,16318,15806],[15802,15806,14270,14254,14270,15266,16318,16318,15806],[15802,15806,14270,14254,14270,15266,16318,16318,16318,15806],[15802,15806,14270,14254,14270,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,14270,14254,14270,15806,14368],[15802,15806,14270,14254,14270,16318,15266,15806],[15802,15806,14270,14254,14270,16318,15266,16318,15806],[15802,15806,14270,14254,14270,16318,15266,16318,16318,15806],[15802,15806,14270,14254,14270,16318,15266,16318,16318,16318,15806],[15802,15806,14270,14254,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,14270,14254,14270,16318,15806,14368],[15802,15806,14270,14254,14270,16318,16318,15266,15806],[15802,15806,14270,14254,14270,16318,16318,15266,16318,15806],[15802,15806,14270,14254,14270,16318,16318,15266,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,15266,16318,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,14270,14254,14270,16318,16318,15806,14368],[15802,15806,14270,14254,14270,16318,16318,16318,15266,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15266,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15266,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,14270,14254,14270,16318,16318,16318,15806,14368],[15802,15806,14270,14254,14270,16318,16318,16318,16318,15266,15806],[15802,15806,14270,14254,14270,16318,16318,16318,16318,15266,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_3 : checkBlock (.three false true) 3 masks4_3 = true := by decide +kernel

def masks4_4 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[13754,15806,16318,14270,13742,0],[15802,15806,16318,14270,14254,898,13758],[15802,15806,16318,14270,14254,898,14270,15806],[15802,15806,16318,14270,14254,898,14270,16318,15806],[15802,15806,16318,14270,14254,898,14270,16318,16318,15806],[15802,15806,16318,14270,14254,898,14270,16318,16318,16318,15806]],
  [[],[15802,15806,16318,14270,14254,13758,14368],[15802,15806,16318,14270,14254,14270,15266,15806],[15802,15806,16318,14270,14254,14270,15266,16318,15806],[15802,15806,16318,14270,14254,14270,15266,16318,16318,15806],[15802,15806,16318,14270,14254,14270,15266,16318,16318,16318,15806],[15802,15806,16318,14270,14254,14270,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,14270,14254,14270,15806,14368],[15802,15806,16318,14270,14254,14270,16318,15266,15806],[15802,15806,16318,14270,14254,14270,16318,15266,16318,15806],[15802,15806,16318,14270,14254,14270,16318,15266,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,15266,16318,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,14270,14254,14270,16318,15806,14368],[15802,15806,16318,14270,14254,14270,16318,16318,15266,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15266,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15266,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,14270,14254,14270,16318,16318,15806,14368],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15266,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15266,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15806,14368],[15802,15806,16318,14270,14254,14270,16318,16318,16318,16318,15266,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_4 : checkBlock (.three false true) 4 masks4_4 = true := by decide +kernel

def masks4_5 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[13754,15806,16318,16318,14270,13742,0],[15802,15806,16318,16318,14270,14254,898,13758],[15802,15806,16318,16318,14270,14254,898,14270,15806],[15802,15806,16318,16318,14270,14254,898,14270,16318,15806],[15802,15806,16318,16318,14270,14254,898,14270,16318,16318,15806],[15802,15806,16318,16318,14270,14254,898,14270,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,14270,14254,13758,14368],[15802,15806,16318,16318,14270,14254,14270,15266,15806],[15802,15806,16318,16318,14270,14254,14270,15266,16318,15806],[15802,15806,16318,16318,14270,14254,14270,15266,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,15266,16318,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,14270,14254,14270,15806,14368],[15802,15806,16318,16318,14270,14254,14270,16318,15266,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15266,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15266,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,14270,14254,14270,16318,15806,14368],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15266,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15266,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15806,14368],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15266,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15806,14368],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_5 : checkBlock (.three false true) 5 masks4_5 = true := by decide +kernel

def masks4_6 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[13754,15806,16318,16318,16318,14270,13742,0],[15802,15806,16318,16318,16318,14270,14254,898,13758],[15802,15806,16318,16318,16318,14270,14254,898,14270,15806],[15802,15806,16318,16318,16318,14270,14254,898,14270,16318,15806],[15802,15806,16318,16318,16318,14270,14254,898,14270,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,898,14270,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,16318,14270,14254,13758,14368],[15802,15806,16318,16318,16318,14270,14254,14270,15266,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15266,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15266,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15266,16318,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,16318,14270,14254,14270,15806,14368],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15266,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15266,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15266,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15806,14368],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15266,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15266,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15806,14368],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15266,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15266,16318,16318,16318,16318,15806]],
  [[],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806,14368],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,16318,15266,16318,16318,16318,16318,15806]]]
private theorem block4_6 : checkBlock (.three false true) 6 masks4_6 = true := by decide +kernel

def masks5_0 : Block := [
  [[],[],[],[],[],[0,12734,16318,16318,12734],[0,12734,16318,16318,16318,12734]],
  [[],[],[],[],[0,12718,14270,16318,12734],[0,12718,14270,16318,16318,12734],[0,12718,14270,16318,16318,16318,12734]],
  [[],[],[],[14368,12734,14254,14270,14782],[14368,12734,14254,14270,16318,14782],[14368,12734,14254,14270,16318,16318,14782],[14368,12734,14254,14270,16318,16318,16318,14782]],
  [[],[],[14368,14782,14270,14254,12734],[14368,14782,14270,14254,14270,14782],[14368,14782,14270,14254,14270,16318,14782],[14368,14782,14270,14254,14270,16318,16318,14782],[14368,14782,14270,14254,14270,16318,16318,16318,14782]],
  [[],[0,12734,16318,14270,12718],[14368,14782,16318,14270,14254,12734],[14368,14782,16318,14270,14254,14270,14782],[14368,14782,16318,14270,14254,14270,16318,14782],[14368,14782,16318,14270,14254,14270,16318,16318,14782],[14368,14782,16318,14270,14254,14270,16318,16318,16318,14782]],
  [[],[0,12734,16318,16318,14270,12718],[14368,14782,16318,16318,14270,14254,12734],[14368,14782,16318,16318,14270,14254,14270,14782],[14368,14782,16318,16318,14270,14254,14270,16318,14782],[14368,14782,16318,16318,14270,14254,14270,16318,16318,14782],[14368,14782,16318,16318,14270,14254,14270,16318,16318,16318,14782]],
  [[],[0,12734,16318,16318,16318,14270,12718],[14368,14782,16318,16318,16318,14270,14254,12734],[14368,14782,16318,16318,16318,14270,14254,14270,14782],[14368,14782,16318,16318,16318,14270,14254,14270,16318,14782],[14368,14782,16318,16318,16318,14270,14254,14270,16318,16318,14782],[14368,14782,16318,16318,16318,14270,14254,14270,16318,16318,16318,14782]]]
private theorem block5_0 : checkBlock (.three true false) 0 masks5_0 = true := by decide +kernel

def masks5_1 : Block := [
  [[],[],[],[],[12730,0,12734,16318,15806],[12730,0,12734,16318,16318,15806],[12730,0,12734,16318,16318,16318,15806]],
  [[],[],[],[14778,12726,13230,14270,15806],[14778,12726,13230,14270,16318,15806],[14778,12726,13230,14270,16318,16318,15806],[14778,12726,13230,14270,16318,16318,16318,15806]],
  [[],[],[14778,14774,13246,14254,13758],[14778,14774,13246,14254,14270,15806],[14778,14774,13246,14254,14270,16318,15806],[14778,14774,13246,14254,14270,16318,16318,15806],[14778,14774,13246,14254,14270,16318,16318,16318,15806]],
  [[],[12730,14774,15294,14270,13742],[14778,14774,15294,14270,14254,13758],[14778,14774,15294,14270,14254,14270,15806],[14778,14774,15294,14270,14254,14270,16318,15806],[14778,14774,15294,14270,14254,14270,16318,16318,15806],[14778,14774,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[12730,14774,15294,16318,14270,13742],[14778,14774,15294,16318,14270,14254,13758],[14778,14774,15294,16318,14270,14254,14270,15806],[14778,14774,15294,16318,14270,14254,14270,16318,15806],[14778,14774,15294,16318,14270,14254,14270,16318,16318,15806],[14778,14774,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[12730,14774,15294,16318,16318,14270,13742],[14778,14774,15294,16318,16318,14270,14254,13758],[14778,14774,15294,16318,16318,14270,14254,14270,15806],[14778,14774,15294,16318,16318,14270,14254,14270,16318,15806],[14778,14774,15294,16318,16318,14270,14254,14270,16318,16318,15806],[14778,14774,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[12730,14774,15294,16318,16318,16318,14270,13742],[14778,14774,15294,16318,16318,16318,14270,14254,13758],[14778,14774,15294,16318,16318,16318,14270,14254,14270,15806],[14778,14774,15294,16318,16318,16318,14270,14254,14270,16318,15806],[14778,14774,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[14778,14774,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_1 : checkBlock (.three true false) 1 masks5_1 = true := by decide +kernel

def masks5_2 : Block := [
  [[],[],[],[15802,12734,898,13246,15806],[15802,12734,898,13246,16318,15806],[15802,12734,898,13246,16318,16318,15806],[15802,12734,898,13246,16318,16318,16318,15806]],
  [[],[],[15802,14782,13238,13230,13758],[15802,14782,13238,13230,14270,15806],[15802,14782,13238,13230,14270,16318,15806],[15802,14782,13238,13230,14270,16318,16318,15806],[15802,14782,13238,13230,14270,16318,16318,16318,15806]],
  [[],[13754,14782,15286,13246,13742],[15802,14782,15286,13246,14254,13758],[15802,14782,15286,13246,14254,14270,15806],[15802,14782,15286,13246,14254,14270,16318,15806],[15802,14782,15286,13246,14254,14270,16318,16318,15806],[15802,14782,15286,13246,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14782,15286,15294,14270,13742],[15802,14782,15286,15294,14270,14254,13758],[15802,14782,15286,15294,14270,14254,14270,15806],[15802,14782,15286,15294,14270,14254,14270,16318,15806],[15802,14782,15286,15294,14270,14254,14270,16318,16318,15806],[15802,14782,15286,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14782,15286,15294,16318,14270,13742],[15802,14782,15286,15294,16318,14270,14254,13758],[15802,14782,15286,15294,16318,14270,14254,14270,15806],[15802,14782,15286,15294,16318,14270,14254,14270,16318,15806],[15802,14782,15286,15294,16318,14270,14254,14270,16318,16318,15806],[15802,14782,15286,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14782,15286,15294,16318,16318,14270,13742],[15802,14782,15286,15294,16318,16318,14270,14254,13758],[15802,14782,15286,15294,16318,16318,14270,14254,14270,15806],[15802,14782,15286,15294,16318,16318,14270,14254,14270,16318,15806],[15802,14782,15286,15294,16318,16318,14270,14254,14270,16318,16318,15806],[15802,14782,15286,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,14782,15286,15294,16318,16318,16318,14270,13742],[15802,14782,15286,15294,16318,16318,16318,14270,14254,13758],[15802,14782,15286,15294,16318,16318,16318,14270,14254,14270,15806],[15802,14782,15286,15294,16318,16318,16318,14270,14254,14270,16318,15806],[15802,14782,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,14782,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_2 : checkBlock (.three true false) 2 masks5_2 = true := by decide +kernel

def masks5_3 : Block := [
  [[],[],[15802,15806,13246,898,12734],[15802,15806,13246,898,13246,15806],[15802,15806,13246,898,13246,16318,15806],[15802,15806,13246,898,13246,16318,16318,15806],[15802,15806,13246,898,13246,16318,16318,16318,15806]],
  [[],[13754,15806,15294,13238,12718],[15802,15806,15294,13238,13230,13758],[15802,15806,15294,13238,13230,14270,15806],[15802,15806,15294,13238,13230,14270,16318,15806],[15802,15806,15294,13238,13230,14270,16318,16318,15806],[15802,15806,15294,13238,13230,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15294,15286,13246,13742],[15802,15806,15294,15286,13246,14254,13758],[15802,15806,15294,15286,13246,14254,14270,15806],[15802,15806,15294,15286,13246,14254,14270,16318,15806],[15802,15806,15294,15286,13246,14254,14270,16318,16318,15806],[15802,15806,15294,15286,13246,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15294,15286,15294,14270,13742],[15802,15806,15294,15286,15294,14270,14254,13758],[15802,15806,15294,15286,15294,14270,14254,14270,15806],[15802,15806,15294,15286,15294,14270,14254,14270,16318,15806],[15802,15806,15294,15286,15294,14270,14254,14270,16318,16318,15806],[15802,15806,15294,15286,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15294,15286,15294,16318,14270,13742],[15802,15806,15294,15286,15294,16318,14270,14254,13758],[15802,15806,15294,15286,15294,16318,14270,14254,14270,15806],[15802,15806,15294,15286,15294,16318,14270,14254,14270,16318,15806],[15802,15806,15294,15286,15294,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15294,15286,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15294,15286,15294,16318,16318,14270,13742],[15802,15806,15294,15286,15294,16318,16318,14270,14254,13758],[15802,15806,15294,15286,15294,16318,16318,14270,14254,14270,15806],[15802,15806,15294,15286,15294,16318,16318,14270,14254,14270,16318,15806],[15802,15806,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,15294,15286,15294,16318,16318,16318,14270,13742],[15802,15806,15294,15286,15294,16318,16318,16318,14270,14254,13758],[15802,15806,15294,15286,15294,16318,16318,16318,14270,14254,14270,15806],[15802,15806,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_3 : checkBlock (.three true false) 3 masks5_3 = true := by decide +kernel

def masks5_4 : Block := [
  [[],[12730,15806,16318,12734,0],[15802,15806,16318,13246,898,12734],[15802,15806,16318,13246,898,13246,15806],[15802,15806,16318,13246,898,13246,16318,15806],[15802,15806,16318,13246,898,13246,16318,16318,15806],[15802,15806,16318,13246,898,13246,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,13238,12718],[15802,15806,16318,15294,13238,13230,13758],[15802,15806,16318,15294,13238,13230,14270,15806],[15802,15806,16318,15294,13238,13230,14270,16318,15806],[15802,15806,16318,15294,13238,13230,14270,16318,16318,15806],[15802,15806,16318,15294,13238,13230,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,15286,13246,13742],[15802,15806,16318,15294,15286,13246,14254,13758],[15802,15806,16318,15294,15286,13246,14254,14270,15806],[15802,15806,16318,15294,15286,13246,14254,14270,16318,15806],[15802,15806,16318,15294,15286,13246,14254,14270,16318,16318,15806],[15802,15806,16318,15294,15286,13246,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,15286,15294,14270,13742],[15802,15806,16318,15294,15286,15294,14270,14254,13758],[15802,15806,16318,15294,15286,15294,14270,14254,14270,15806],[15802,15806,16318,15294,15286,15294,14270,14254,14270,16318,15806],[15802,15806,16318,15294,15286,15294,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15294,15286,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,15286,15294,16318,14270,13742],[15802,15806,16318,15294,15286,15294,16318,14270,14254,13758],[15802,15806,16318,15294,15286,15294,16318,14270,14254,14270,15806],[15802,15806,16318,15294,15286,15294,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,15286,15294,16318,16318,14270,13742],[15802,15806,16318,15294,15286,15294,16318,16318,14270,14254,13758],[15802,15806,16318,15294,15286,15294,16318,16318,14270,14254,14270,15806],[15802,15806,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,15294,15286,15294,16318,16318,16318,14270,13742],[15802,15806,16318,15294,15286,15294,16318,16318,16318,14270,14254,13758],[15802,15806,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_4 : checkBlock (.three true false) 4 masks5_4 = true := by decide +kernel

def masks5_5 : Block := [
  [[],[12730,15806,16318,16318,12734,0],[15802,15806,16318,16318,13246,898,12734],[15802,15806,16318,16318,13246,898,13246,15806],[15802,15806,16318,16318,13246,898,13246,16318,15806],[15802,15806,16318,16318,13246,898,13246,16318,16318,15806],[15802,15806,16318,16318,13246,898,13246,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,13238,12718],[15802,15806,16318,16318,15294,13238,13230,13758],[15802,15806,16318,16318,15294,13238,13230,14270,15806],[15802,15806,16318,16318,15294,13238,13230,14270,16318,15806],[15802,15806,16318,16318,15294,13238,13230,14270,16318,16318,15806],[15802,15806,16318,16318,15294,13238,13230,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,15286,13246,13742],[15802,15806,16318,16318,15294,15286,13246,14254,13758],[15802,15806,16318,16318,15294,15286,13246,14254,14270,15806],[15802,15806,16318,16318,15294,15286,13246,14254,14270,16318,15806],[15802,15806,16318,16318,15294,15286,13246,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15294,15286,13246,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,15286,15294,14270,13742],[15802,15806,16318,16318,15294,15286,15294,14270,14254,13758],[15802,15806,16318,16318,15294,15286,15294,14270,14254,14270,15806],[15802,15806,16318,16318,15294,15286,15294,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15294,15286,15294,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15294,15286,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,15286,15294,16318,14270,13742],[15802,15806,16318,16318,15294,15286,15294,16318,14270,14254,13758],[15802,15806,16318,16318,15294,15286,15294,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,15286,15294,16318,16318,14270,13742],[15802,15806,16318,16318,15294,15286,15294,16318,16318,14270,14254,13758],[15802,15806,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,13742],[15802,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_5 : checkBlock (.three true false) 5 masks5_5 = true := by decide +kernel

def masks5_6 : Block := [
  [[],[12730,15806,16318,16318,16318,12734,0],[15802,15806,16318,16318,16318,13246,898,12734],[15802,15806,16318,16318,16318,13246,898,13246,15806],[15802,15806,16318,16318,16318,13246,898,13246,16318,15806],[15802,15806,16318,16318,16318,13246,898,13246,16318,16318,15806],[15802,15806,16318,16318,16318,13246,898,13246,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,13238,12718],[15802,15806,16318,16318,16318,15294,13238,13230,13758],[15802,15806,16318,16318,16318,15294,13238,13230,14270,15806],[15802,15806,16318,16318,16318,15294,13238,13230,14270,16318,15806],[15802,15806,16318,16318,16318,15294,13238,13230,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,13238,13230,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,15286,13246,13742],[15802,15806,16318,16318,16318,15294,15286,13246,14254,13758],[15802,15806,16318,16318,16318,15294,15286,13246,14254,14270,15806],[15802,15806,16318,16318,16318,15294,15286,13246,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15294,15286,13246,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,15286,13246,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,15286,15294,14270,13742],[15802,15806,16318,16318,16318,15294,15286,15294,14270,14254,13758],[15802,15806,16318,16318,16318,15294,15286,15294,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15294,15286,15294,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,15286,15294,16318,14270,13742],[15802,15806,16318,16318,16318,15294,15286,15294,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15294,15286,15294,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,13742],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,14270,14254,14270,16318,16318,16318,15806]],
  [[],[13754,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,13742],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,13758],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,15806],[15802,15806,16318,16318,16318,15294,15286,15294,16318,16318,16318,14270,14254,14270,16318,16318,16318,15806]]]
private theorem block5_6 : checkBlock (.three true false) 6 masks5_6 = true := by decide +kernel

def masks6_0 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[],[12714,12726,15294,16318,13758],[12714,12726,15294,16318,16318,13758],[12714,12726,15294,16318,16318,16318,13758]],
  [[],[],[],[13738,12734,15286,15294,13758],[13738,12734,15286,15294,16318,13758],[13738,12734,15286,15294,16318,16318,13758],[13738,12734,15286,15294,16318,16318,16318,13758]],
  [[],[],[13738,13758,15294,15286,12734],[13738,13758,15294,15286,15294,13758],[13738,13758,15294,15286,15294,16318,13758],[13738,13758,15294,15286,15294,16318,16318,13758],[13738,13758,15294,15286,15294,16318,16318,16318,13758]],
  [[],[12714,13758,16318,15294,12726],[13738,13758,16318,15294,15286,12734],[13738,13758,16318,15294,15286,15294,13758],[13738,13758,16318,15294,15286,15294,16318,13758],[13738,13758,16318,15294,15286,15294,16318,16318,13758],[13738,13758,16318,15294,15286,15294,16318,16318,16318,13758]],
  [[],[12714,13758,16318,16318,15294,12726],[13738,13758,16318,16318,15294,15286,12734],[13738,13758,16318,16318,15294,15286,15294,13758],[13738,13758,16318,16318,15294,15286,15294,16318,13758],[13738,13758,16318,16318,15294,15286,15294,16318,16318,13758],[13738,13758,16318,16318,15294,15286,15294,16318,16318,16318,13758]],
  [[],[12714,13758,16318,16318,16318,15294,12726],[13738,13758,16318,16318,16318,15294,15286,12734],[13738,13758,16318,16318,16318,15294,15286,15294,13758],[13738,13758,16318,16318,16318,15294,15286,15294,16318,13758],[13738,13758,16318,16318,16318,15294,15286,15294,16318,16318,13758],[13738,13758,16318,16318,16318,15294,15286,15294,16318,16318,16318,13758]]]
private theorem block6_0 : checkBlock (.three true true) 0 masks6_0 = true := by decide +kernel

def masks6_1 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[],[13754,12718,13238,15294,15806],[13754,12718,13238,15294,16318,15806],[13754,12718,13238,15294,16318,16318,15806],[13754,12718,13238,15294,16318,16318,16318,15806]],
  [[],[],[13754,13742,13246,15286,14782],[13754,13742,13246,15286,15294,15806],[13754,13742,13246,15286,15294,16318,15806],[13754,13742,13246,15286,15294,16318,16318,15806],[13754,13742,13246,15286,15294,16318,16318,16318,15806]],
  [[],[12730,13742,14270,15294,14774],[13754,13742,14270,15294,15286,14782],[13754,13742,14270,15294,15286,15294,15806],[13754,13742,14270,15294,15286,15294,16318,15806],[13754,13742,14270,15294,15286,15294,16318,16318,15806],[13754,13742,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[12730,13742,14270,16318,15294,14774],[13754,13742,14270,16318,15294,15286,14782],[13754,13742,14270,16318,15294,15286,15294,15806],[13754,13742,14270,16318,15294,15286,15294,16318,15806],[13754,13742,14270,16318,15294,15286,15294,16318,16318,15806],[13754,13742,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[12730,13742,14270,16318,16318,15294,14774],[13754,13742,14270,16318,16318,15294,15286,14782],[13754,13742,14270,16318,16318,15294,15286,15294,15806],[13754,13742,14270,16318,16318,15294,15286,15294,16318,15806],[13754,13742,14270,16318,16318,15294,15286,15294,16318,16318,15806],[13754,13742,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[12730,13742,14270,16318,16318,16318,15294,14774],[13754,13742,14270,16318,16318,16318,15294,15286,14782],[13754,13742,14270,16318,16318,16318,15294,15286,15294,15806],[13754,13742,14270,16318,16318,16318,15294,15286,15294,16318,15806],[13754,13742,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[13754,13742,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_1 : checkBlock (.three true true) 1 masks6_1 = true := by decide +kernel

def masks6_2 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[],[15802,13758,13230,13238,14782],[15802,13758,13230,13238,15294,15806],[15802,13758,13230,13238,15294,16318,15806],[15802,13758,13230,13238,15294,16318,16318,15806],[15802,13758,13230,13238,15294,16318,16318,16318,15806]],
  [[],[14778,13758,14254,13246,14774],[15802,13758,14254,13246,15286,14782],[15802,13758,14254,13246,15286,15294,15806],[15802,13758,14254,13246,15286,15294,16318,15806],[15802,13758,14254,13246,15286,15294,16318,16318,15806],[15802,13758,14254,13246,15286,15294,16318,16318,16318,15806]],
  [[],[14778,13758,14254,14270,15294,14774],[15802,13758,14254,14270,15294,15286,14782],[15802,13758,14254,14270,15294,15286,15294,15806],[15802,13758,14254,14270,15294,15286,15294,16318,15806],[15802,13758,14254,14270,15294,15286,15294,16318,16318,15806],[15802,13758,14254,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,13758,14254,14270,16318,15294,14774],[15802,13758,14254,14270,16318,15294,15286,14782],[15802,13758,14254,14270,16318,15294,15286,15294,15806],[15802,13758,14254,14270,16318,15294,15286,15294,16318,15806],[15802,13758,14254,14270,16318,15294,15286,15294,16318,16318,15806],[15802,13758,14254,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,13758,14254,14270,16318,16318,15294,14774],[15802,13758,14254,14270,16318,16318,15294,15286,14782],[15802,13758,14254,14270,16318,16318,15294,15286,15294,15806],[15802,13758,14254,14270,16318,16318,15294,15286,15294,16318,15806],[15802,13758,14254,14270,16318,16318,15294,15286,15294,16318,16318,15806],[15802,13758,14254,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,13758,14254,14270,16318,16318,16318,15294,14774],[15802,13758,14254,14270,16318,16318,16318,15294,15286,14782],[15802,13758,14254,14270,16318,16318,16318,15294,15286,15294,15806],[15802,13758,14254,14270,16318,16318,16318,15294,15286,15294,16318,15806],[15802,13758,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[15802,13758,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_2 : checkBlock (.three true true) 2 masks6_2 = true := by decide +kernel

def masks6_3 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[14778,15806,14270,13230,12726],[15802,15806,14270,13230,13238,14782],[15802,15806,14270,13230,13238,15294,15806],[15802,15806,14270,13230,13238,15294,16318,15806],[15802,15806,14270,13230,13238,15294,16318,16318,15806],[15802,15806,14270,13230,13238,15294,16318,16318,16318,15806]],
  [[],[14778,15806,14270,14254,13246,14774],[15802,15806,14270,14254,13246,15286,14782],[15802,15806,14270,14254,13246,15286,15294,15806],[15802,15806,14270,14254,13246,15286,15294,16318,15806],[15802,15806,14270,14254,13246,15286,15294,16318,16318,15806],[15802,15806,14270,14254,13246,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,14270,14254,14270,15294,14774],[15802,15806,14270,14254,14270,15294,15286,14782],[15802,15806,14270,14254,14270,15294,15286,15294,15806],[15802,15806,14270,14254,14270,15294,15286,15294,16318,15806],[15802,15806,14270,14254,14270,15294,15286,15294,16318,16318,15806],[15802,15806,14270,14254,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,14270,14254,14270,16318,15294,14774],[15802,15806,14270,14254,14270,16318,15294,15286,14782],[15802,15806,14270,14254,14270,16318,15294,15286,15294,15806],[15802,15806,14270,14254,14270,16318,15294,15286,15294,16318,15806],[15802,15806,14270,14254,14270,16318,15294,15286,15294,16318,16318,15806],[15802,15806,14270,14254,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,14270,14254,14270,16318,16318,15294,14774],[15802,15806,14270,14254,14270,16318,16318,15294,15286,14782],[15802,15806,14270,14254,14270,16318,16318,15294,15286,15294,15806],[15802,15806,14270,14254,14270,16318,16318,15294,15286,15294,16318,15806],[15802,15806,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,14270,14254,14270,16318,16318,16318,15294,14774],[15802,15806,14270,14254,14270,16318,16318,16318,15294,15286,14782],[15802,15806,14270,14254,14270,16318,16318,16318,15294,15286,15294,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_3 : checkBlock (.three true true) 3 masks6_3 = true := by decide +kernel

def masks6_4 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[14778,15806,16318,14270,13230,12726],[15802,15806,16318,14270,13230,13238,14782],[15802,15806,16318,14270,13230,13238,15294,15806],[15802,15806,16318,14270,13230,13238,15294,16318,15806],[15802,15806,16318,14270,13230,13238,15294,16318,16318,15806],[15802,15806,16318,14270,13230,13238,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,14270,14254,13246,14774],[15802,15806,16318,14270,14254,13246,15286,14782],[15802,15806,16318,14270,14254,13246,15286,15294,15806],[15802,15806,16318,14270,14254,13246,15286,15294,16318,15806],[15802,15806,16318,14270,14254,13246,15286,15294,16318,16318,15806],[15802,15806,16318,14270,14254,13246,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,14270,14254,14270,15294,14774],[15802,15806,16318,14270,14254,14270,15294,15286,14782],[15802,15806,16318,14270,14254,14270,15294,15286,15294,15806],[15802,15806,16318,14270,14254,14270,15294,15286,15294,16318,15806],[15802,15806,16318,14270,14254,14270,15294,15286,15294,16318,16318,15806],[15802,15806,16318,14270,14254,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,14270,14254,14270,16318,15294,14774],[15802,15806,16318,14270,14254,14270,16318,15294,15286,14782],[15802,15806,16318,14270,14254,14270,16318,15294,15286,15294,15806],[15802,15806,16318,14270,14254,14270,16318,15294,15286,15294,16318,15806],[15802,15806,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,14270,14254,14270,16318,16318,15294,14774],[15802,15806,16318,14270,14254,14270,16318,16318,15294,15286,14782],[15802,15806,16318,14270,14254,14270,16318,16318,15294,15286,15294,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,14270,14254,14270,16318,16318,16318,15294,14774],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15294,15286,14782],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_4 : checkBlock (.three true true) 4 masks6_4 = true := by decide +kernel

def masks6_5 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[14778,15806,16318,16318,14270,13230,12726],[15802,15806,16318,16318,14270,13230,13238,14782],[15802,15806,16318,16318,14270,13230,13238,15294,15806],[15802,15806,16318,16318,14270,13230,13238,15294,16318,15806],[15802,15806,16318,16318,14270,13230,13238,15294,16318,16318,15806],[15802,15806,16318,16318,14270,13230,13238,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,14270,14254,13246,14774],[15802,15806,16318,16318,14270,14254,13246,15286,14782],[15802,15806,16318,16318,14270,14254,13246,15286,15294,15806],[15802,15806,16318,16318,14270,14254,13246,15286,15294,16318,15806],[15802,15806,16318,16318,14270,14254,13246,15286,15294,16318,16318,15806],[15802,15806,16318,16318,14270,14254,13246,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,14270,14254,14270,15294,14774],[15802,15806,16318,16318,14270,14254,14270,15294,15286,14782],[15802,15806,16318,16318,14270,14254,14270,15294,15286,15294,15806],[15802,15806,16318,16318,14270,14254,14270,15294,15286,15294,16318,15806],[15802,15806,16318,16318,14270,14254,14270,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,14270,14254,14270,16318,15294,14774],[15802,15806,16318,16318,14270,14254,14270,16318,15294,15286,14782],[15802,15806,16318,16318,14270,14254,14270,16318,15294,15286,15294,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,14270,14254,14270,16318,16318,15294,14774],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15294,15286,14782],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,14774],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,14782],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_5 : checkBlock (.three true true) 5 masks6_5 = true := by decide +kernel

def masks6_6 : Block := [
  [[],[],[],[],[],[],[]],
  [[],[14778,15806,16318,16318,16318,14270,13230,12726],[15802,15806,16318,16318,16318,14270,13230,13238,14782],[15802,15806,16318,16318,16318,14270,13230,13238,15294,15806],[15802,15806,16318,16318,16318,14270,13230,13238,15294,16318,15806],[15802,15806,16318,16318,16318,14270,13230,13238,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,13230,13238,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,16318,14270,14254,13246,14774],[15802,15806,16318,16318,16318,14270,14254,13246,15286,14782],[15802,15806,16318,16318,16318,14270,14254,13246,15286,15294,15806],[15802,15806,16318,16318,16318,14270,14254,13246,15286,15294,16318,15806],[15802,15806,16318,16318,16318,14270,14254,13246,15286,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,13246,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,16318,14270,14254,14270,15294,14774],[15802,15806,16318,16318,16318,14270,14254,14270,15294,15286,14782],[15802,15806,16318,16318,16318,14270,14254,14270,15294,15286,15294,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15294,15286,15294,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,16318,14270,14254,14270,16318,15294,14774],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15294,15286,14782],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15294,15286,15294,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,14774],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,15286,14782],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,15294,15286,15294,16318,16318,16318,15806]],
  [[],[14778,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,14774],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,14782],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,15806],[15802,15806,16318,16318,16318,14270,14254,14270,16318,16318,16318,15294,15286,15294,16318,16318,16318,15806]]]
private theorem block6_6 : checkBlock (.three true true) 6 masks6_6 = true := by decide +kernel


theorem allBlocks (p : Plan) (x : Nat) (hx : x ≤ 6) :
    ∃ ms : Block, checkBlock p x ms = true := by
  have he : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
  cases p with
  | short =>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_, block0_0⟩
    · exact ⟨_, block0_1⟩
    · exact ⟨_, block0_2⟩
    · exact ⟨_, block0_3⟩
    · exact ⟨_, block0_4⟩
    · exact ⟨_, block0_5⟩
    · exact ⟨_, block0_6⟩
  | pair u =>
    cases u
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block1_0⟩
      · exact ⟨_, block1_1⟩
      · exact ⟨_, block1_2⟩
      · exact ⟨_, block1_3⟩
      · exact ⟨_, block1_4⟩
      · exact ⟨_, block1_5⟩
      · exact ⟨_, block1_6⟩
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block2_0⟩
      · exact ⟨_, block2_1⟩
      · exact ⟨_, block2_2⟩
      · exact ⟨_, block2_3⟩
      · exact ⟨_, block2_4⟩
      · exact ⟨_, block2_5⟩
      · exact ⟨_, block2_6⟩
  | three v rev =>
    cases v <;> cases rev
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block3_0⟩
      · exact ⟨_, block3_1⟩
      · exact ⟨_, block3_2⟩
      · exact ⟨_, block3_3⟩
      · exact ⟨_, block3_4⟩
      · exact ⟨_, block3_5⟩
      · exact ⟨_, block3_6⟩
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block4_0⟩
      · exact ⟨_, block4_1⟩
      · exact ⟨_, block4_2⟩
      · exact ⟨_, block4_3⟩
      · exact ⟨_, block4_4⟩
      · exact ⟨_, block4_5⟩
      · exact ⟨_, block4_6⟩
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block5_0⟩
      · exact ⟨_, block5_1⟩
      · exact ⟨_, block5_2⟩
      · exact ⟨_, block5_3⟩
      · exact ⟨_, block5_4⟩
      · exact ⟨_, block5_5⟩
      · exact ⟨_, block5_6⟩
    · rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_, block6_0⟩
      · exact ⟨_, block6_1⟩
      · exact ⟨_, block6_2⟩
      · exact ⟨_, block6_3⟩
      · exact ⟨_, block6_4⟩
      · exact ⟨_, block6_5⟩
      · exact ⟨_, block6_6⟩

end GP

/-! ## Rows -/

/-! # From the bounded table to labelled rows of any circumference

Normalize the first row to zero. The remaining rows may coincide with
each other or with zero. When there are three seeds the second flag
in the plan records a strict reversal, so equality has one encoding.
-/
namespace GP

theorem finite_certificate (p : Plan) (x y z : Nat)
    (hx : x ≤ 6) (hy : y ≤ 6) (hz : z ≤ 6) (hp : 0 < z)
    (hc : 5 ≤ x+y+z) (ha : p.allowed x y = true) :
    ∃ ms, checkCase p x y z ms = true := by
  obtain ⟨tbl, ht⟩ := allBlocks p x hx
  simp only [checkBlock, List.all_eq_true, List.mem_range] at ht
  have he := ht y (by omega) z (by omega)
  simp only [ha, decide_eq_true hp, decide_eq_true hc, Bool.and_self,
    Bool.not_true, Bool.false_or] at he
  exact ⟨_, he⟩

/-- Conditions needed for a strip, independent of the chosen row labels. -/
def Valid (w : Nat) (F : Int → Nat) : Prop :=
  (∀ r, atRow (good w) F r) ∧ ∃ r, live w (F r) = true

/-- Test the entire congruence class of a label. -/
def AllLifts (c : Nat) (test : RowTest) (F : Int → Nat) (r : Int) : Prop :=
  ∀ t : Int, atRow test F (r + t * (c : Int))

private theorem all_of_period {c : Nat} {test : RowTest} {F : Int → Nat} {r : Int}
    (per : ∀ i t : Int, F (i+t*(c:Int)) = F i) (h : atRow test F r) :
    AllLifts c test F r := by
  intro t
  unfold atRow
  rw [show r+t*(c:Int)-1 = r-1+t*(c:Int) by omega,
      show r+t*(c:Int)+1 = r+1+t*(c:Int) by omega, per, per, per]
  exact h

theorem unlimited (p : Plan) (c x y : Nat) (hc : 5 ≤ c) (hs : x+y < c)
    (ha : p.allowed (min x 6) (min y 6) = true) :
    ∃ F, Valid p.width F ∧ AllLifts c p.first F 0 ∧
      AllLifts c p.second F x ∧ AllLifts c p.third F (x+y : Nat) := by
  let z := c-(x+y)
  obtain ⟨m, hm⟩ := finite_certificate p (min x 6) (min y 6) (min z 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) ha
  obtain ⟨F, per, ok, ne, a, b, d⟩ := pumpRows (good p.width)
    p.first p.second p.third (live p.width) x y z (by omega) (by omega) m hm
  rw [show x+y+z = c by omega] at per
  exact ⟨F, ⟨ok,ne⟩, all_of_period per a, all_of_period per b, all_of_period per d⟩

private theorem residue (c : Nat) (hc : 5 ≤ c) (r : Int) :
    ∃ n : Nat, n < c ∧ ∃ t : Int, r = (n : Int) + t * (c : Int) := by
  have h := Int.emod_nonneg r (show (c : Int) ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos r (show (0 : Int) < c by omega)
  refine ⟨(r % c).toNat, by omega, r / c, ?_⟩
  rw [Int.toNat_of_nonneg h, Int.mul_comm]
  exact (Int.emod_add_mul_ediv r _).symm

theorem AllLifts.shift {c : Nat} {test : RowTest} {F : Int → Nat} {r s : Int}
    (h : AllLifts c test F r) (hs : ∃ t : Int, s = r + t * (c : Int)) :
    AllLifts c test F s := by
  obtain ⟨t, rfl⟩ := hs
  intro u
  simpa only [Int.add_mul, Int.add_assoc] using h (t + u)

/-- One common obstruction handles all four excluded singleton types. -/
theorem short_rows {c : Nat} (hc : 5 ≤ c) :
    ∃ F, Valid 3 F ∧ AllLifts c avoid3 F 0 := by
  obtain ⟨F, h, ha, _⟩ := unlimited .short c 0 0 hc (by omega) rfl
  exact ⟨F, h, ha⟩

theorem pair_rows {c : Nat} (hc : 5 ≤ c) (u : Bool) (r : Int) :
    ∃ F, Valid 5 F ∧ AllLifts c (avoid 5 1 u) F 0 ∧
      AllLifts c (avoid 5 2 true) F r := by
  obtain ⟨x, hx, hr⟩ := residue c hc r
  obtain ⟨F, h, ha, hb, _⟩ := unlimited (.pair u) c x 0 hc (by omega) rfl
  exact ⟨F, h, ha, hb.shift hr⟩

theorem three_rows {c : Nat} (hc : 5 ≤ c) (v : Bool) (r s : Int) :
    ∃ F, Valid 7 F ∧ AllLifts c (avoid 7 2 true) F 0 ∧
      AllLifts c (avoid 7 3 v) F r ∧ AllLifts c (avoid 7 4 true) F s := by
  obtain ⟨x, hx, hr⟩ := residue c hc r
  obtain ⟨y, hy, hs⟩ := residue c hc s
  by_cases hxy : x ≤ y
  · obtain ⟨F, h, ha, hb, hd⟩ := unlimited (.three v false) c x (y-x) hc (by omega) rfl
    rw [show x + (y-x) = y by omega] at hd
    exact ⟨F, h, ha, hb.shift hr, hd.shift hs⟩
  · have allowed : (Plan.three v true).allowed (min y 6) (min (x-y) 6) = true := by
      simp only [Plan.allowed, Bool.not_true, Bool.false_or, bne_iff_ne]
      omega
    obtain ⟨F, h, ha, hb, hd⟩ := unlimited (.three v true) c y (x-y) hc (by omega) allowed
    rw [show y + (x-y) = x by omega] at hd
    exact ⟨F, h, ha, hd.shift hr, hb.shift hs⟩

end GP

/-! ## Charge -/

/-! # Cyclic discharging on a periodic column sequence

The credit is a potential evaluated on the *preceding* six column counts.
Each forbidden word is used at the transition where its rightmost digit is read.
The inequality telescopes over a period, even when the period is shorter than
the length of a forbidden word.
-/
namespace GP

/-- Credit after reading the six counts in chronological order. Each test
corresponds to one or more suffixes, in order of increasing credit. -/
def credit (a b c d e f : Nat) : Nat :=
  if e = 0 ∧ f = 0 then 0
  else if (d = 0 ∧ e = 0 ∧ f = 1) ∨ (c = 0 ∧ d = 1 ∧ e = 1 ∧ f = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 0) then 1
  else if f = 0 ∨ (e = 0 ∧ f = 1) ∨ (c = 0 ∧ d = 0 ∧ e = 1 ∧ f = 1) then 2
  else if (d = 0 ∧ e = 1 ∧ f = 1) ∨ (b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 1 ∧ f = 1)
    then 3
  else 4

/-- One step of the discharging argument. Only the incoming count pays. -/
private theorem credit_step (a b c d e f g : Nat)
    (ht : e = 0 → f = 0 → g = 0 → False)
    (hi : e = 0 → f = 1 → g = 0 → False)
    (ha : c = 0 → d = 1 → e = 1 → f = 0 → g = 0 → False)
    (hr : c = 0 → d = 0 → e = 1 → f = 1 → g = 0 → False)
    (hb : a = 0 → b = 0 → c = 1 → d = 1 → e = 1 → f = 0 → g = 0 → False) :
    2 + credit b c d e f g ≤ 3 * g + credit a b c d e f := by
  -- Sufficient upper bounds for the credit after the transition.
  have q0 (h : f = 0 ∧ g = 0) : credit b c d e f g ≤ 0 := by
    unfold credit
    rw [if_pos h]
    decide
  have q1 (h : (e = 0 ∧ f = 0 ∧ g = 1) ∨ (d = 0 ∧ e = 1 ∧ f = 1 ∧ g = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 0)) :
      credit b c d e f g ≤ 1 := by
    unfold credit
    rw [if_pos h]
    split <;> decide
  have q2 (h : g = 0 ∨ (f = 0 ∧ g = 1) ∨ (d = 0 ∧ e = 0 ∧ f = 1 ∧ g = 1)) :
      credit b c d e f g ≤ 2 := by
    unfold credit
    rw [if_pos h]
    repeat' split
    all_goals decide
  have q3 (h : (e = 0 ∧ f = 1 ∧ g = 1) ∨
      (c = 0 ∧ d = 0 ∧ e = 1 ∧ f = 1 ∧ g = 1)) :
      credit b c d e f g ≤ 3 := by
    unfold credit
    rw [if_pos h]
    repeat' split
    all_goals decide
  have q4 : credit b c d e f g ≤ 4 := by
    unfold credit
    repeat' split
    all_goals decide
  by_cases hz : g = 0
  · -- Empty column. All five forbidden-word hypotheses enter here.
    rw [show 3 * g = 0 by rw [hz], Nat.zero_add]
    conv => rhs; unfold credit
    split
    · rename_i h
      exact False.elim (ht h.1 h.2 hz)
    split
    · rename_i h
      rcases h with ⟨_, he, hf⟩ | ⟨hc, hd, he, hf⟩ | ⟨wa, wb, wc, wd, we, wf⟩
      · exact False.elim (hi he hf hz)
      · exact False.elim (ha hc hd he hf hz)
      · exact False.elim (hb wa wb wc wd we wf hz)
    split
    · rename_i h
      rcases h with hf | ⟨he, hf⟩ | ⟨hc, hd, he, hf⟩
      · exact Nat.add_le_add_left (q0 ⟨hf, hz⟩) 2
      · exact False.elim (hi he hf hz)
      · exact False.elim (hr hc hd he hf hz)
    split
    · rename_i h
      rcases h with ⟨hd, he, hf⟩ | ⟨hb', hc, hd, he, hf⟩
      · exact Nat.add_le_add_left (q1 (.inr (.inl ⟨hd,he,hf,hz⟩))) 2
      · exact Nat.add_le_add_left (q1 (.inr (.inr ⟨hb',hc,hd,he,hf,hz⟩))) 2
    exact Nat.add_le_add_left (q2 (.inl hz)) 2
  by_cases ho : g = 1
  · -- A singleton can increase the credit by at most one.
    rw [show 3 * g = 3 by rw [ho]]
    conv => rhs; unfold credit
    split
    · rename_i h
      exact Nat.add_le_add_left (q1 (.inl ⟨h.1,h.2,ho⟩)) 2
    split
    · rename_i h
      apply Nat.add_le_add_left (m := 2) _ 2
      apply q2
      rcases h with ⟨hd, he, hf⟩ | ⟨_, _, _, hf⟩ | ⟨_, _, _, _, _, hf⟩
      · exact .inr (.inr ⟨hd,he,hf,ho⟩)
      · exact .inr (.inl ⟨hf,ho⟩)
      · exact .inr (.inl ⟨hf,ho⟩)
    split
    · rename_i h
      apply Nat.add_le_add_left (m := 3) _ 2
      rcases h with hf | ⟨he, hf⟩ | ⟨hc, hd, he, hf⟩
      · exact Nat.le_trans (q2 (.inr (.inl ⟨hf,ho⟩))) (by decide)
      · exact q3 (.inl ⟨he,hf,ho⟩)
      · exact q3 (.inr ⟨hc,hd,he,hf,ho⟩)
    split
    · exact Nat.add_le_add_left q4 2
    · exact Nat.le_trans (Nat.add_le_add_left q4 2) (by decide)
  -- A column with at least two seeds always pays for the maximum increase.
  exact Nat.le_trans (Nat.add_le_add_left q4 2) (by omega)

def balance (s : Int → Nat) (i : Int) : Nat :=
  credit (s (i + -6)) (s (i + -5)) (s (i + -4)) (s (i + -3))
    (s (i + -2)) (s (i + -1))

private theorem sum_last (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

/-- A periodic word avoiding 000, 010, 01100, 00110 and 0011100
has average count at least two thirds. -/
theorem charge (k : Nat) (_hk : 0 < k) (s : Int → Nat)
    (period : ∀ i, s (i + (k : Int)) = s i)
    (triple : ∀ i, s i = 0 → s (i+1) = 0 → s (i+2) = 0 → False)
    (isol : ∀ i, s i = 0 → s (i+1) = 1 → s (i+2) = 0 → False)
    (a : ∀ i, s i = 0 → s (i+1) = 1 → s (i+2) = 1 → s (i+3) = 0 →
      s (i+4) = 0 → False)
    (ar : ∀ i, s i = 0 → s (i+1) = 0 → s (i+2) = 1 → s (i+3) = 1 →
      s (i+4) = 0 → False)
    (b : ∀ i, s i = 0 → s (i+1) = 0 → s (i+2) = 1 → s (i+3) = 1 →
      s (i+4) = 1 → s (i+5) = 0 → s (i+6) = 0 → False) :
    2 * k ≤ 3 * ((List.range k).map (fun i : Nat => s i)).sum := by
  have step (i : Int) : 2 + balance s (i+1) ≤ 3 * s i + balance s i := by
    simp +arith only [balance]
    rw [Nat.add_comm _ 2]
    apply credit_step
    · simpa +arith using triple (i - 2)
    · simpa +arith using isol (i - 2)
    · simpa +arith using a (i - 4)
    · simpa +arith using ar (i - 4)
    · simpa +arith using b (i - 6)
  have prefix_bound (m : Nat) :
      2 * m + balance s m ≤
      3 * ((List.range m).map (fun i : Nat => s i)).sum + balance s 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sum_last, Int.natCast_succ]
      have h := step m
      omega
  have rotate (j : Int) : s ((k : Int) + j) = s j := by
    rw [Int.add_comm, period]
  have cancel : balance s k = balance s 0 := by
    simp only [balance, rotate, Int.zero_add]
  have finish := prefix_bound k
  rw [cancel] at finish
  omega

end GP

/-! ## Columns -/

/-! # Counting seeds by spoke column

A seed at integer index x occurs in column j when x and j agree modulo k.
The number of entries of a list in a column gives an exact partition of
the list over one period, including for noncanonical representatives.
-/

namespace GP

def inColumn (k : Nat) (j : Int) (x : Int × Bool) : Bool :=
  x.1 % (k : Int) == j % (k : Int)

/-- Column multiplicity in one period of the grid. -/
def column (k : Nat) (S : Seeds) (j : Int) : Nat :=
  (S.filter (inColumn k j)).length

theorem column_period (k : Nat) (S : Seeds) :
    ∀ i, column k S (i+(k:Int)) = column k S i := by
  intro i
  have eq : inColumn k (i + (k : Int)) = inColumn k i := by
    funext x
    simp only [inColumn, Int.add_emod_right]
  rw [column, eq, ← column]

/-- A new entry contributes one to a sum over distinct canonical columns
precisely when its representative is among them. -/
private theorem column_increment (k : Nat) (x : Int × Bool) (S : Seeds)
    (J : List Nat) (hn : J.Nodup) (hb : ∀ j ∈ J, j < k) :
    (J.map (fun j : Nat => column k (x :: S) j)).sum =
      (J.map (fun j : Nat => column k S j)).sum +
        (if (x.1 % (k : Int)).toNat ∈ J then 1 else 0) := by
  induction J with
  | nil => simp
  | cons j J ih =>
    obtain ⟨hne, hn'⟩ := List.nodup_cons.mp hn
    have hj := hb j (List.mem_cons_self ..)
    have ih' := ih hn' (fun i hi => hb i (List.mem_cons_of_mem j hi))
    have test : inColumn k j x = true ↔ (x.1 % (k : Int)).toNat = j := by
      have := Int.emod_nonneg x.1 (show (k : Int) ≠ 0 by omega)
      simp only [inColumn, beq_iff_eq,
        Int.emod_eq_of_lt (show 0 ≤ (j : Int) by omega) (show (j : Int) < k by omega)]
      omega
    simp only [List.map_cons, List.sum_cons, ih', List.mem_cons]
    by_cases h : (x.1 % (k : Int)).toNat = j
    · have hnot : (x.1 % (k : Int)).toNat ∉ J := h ▸ hne
      rw [if_neg hnot, if_pos (Or.inl h)]
      simp only [column, List.filter_cons, if_pos (test.mpr h), List.length_cons]
      omega
    · have miss : ¬inColumn k j x = true := mt test.mp h
      simp only [h, false_or, column, List.filter_cons, if_neg miss, Nat.add_assoc]

/-- Summing all column counts over one period counts each seed once. -/
theorem column_sum (k : Nat) (hk : 0 < k) (S : Seeds) :
    ((List.range k).map (fun i : Nat => column k S i)).sum = S.length := by
  induction S with
  | nil =>
    suffices ∀ J : List Nat, (J.map (fun i : Nat => column k [] i)).sum = 0 from
      this (List.range k)
    intro J
    induction J with
    | nil => rfl
    | cons j J ih => rw [List.map_cons, List.sum_cons, ih]; rfl
  | cons x S ih =>
    have xin : (x.1 % (k : Int)).toNat ∈ List.range k := by
      have := Int.emod_lt_of_pos x.1 (show 0 < (k : Int) by omega)
      exact List.mem_range.mpr (by omega)
    rw [column_increment k x S _ List.nodup_range (fun _ hj => List.mem_range.mp hj),
      if_pos xin, ih, List.length_cons]

private theorem column_witness {k : Nat} {j r q : Int} {x : Int × Bool}
    (h : j + r * (k : Int) = x.1 + q * (k : Int)) :
    inColumn k j x = true := by
  rw [inColumn, beq_iff_eq]
  have e := congrArg (fun z : Int => z % (k : Int)) h
  simp only [Int.add_mul_emod_self_right] at e
  exact e.symm

/-- An empty column has no seed at any lift of any row. -/
theorem column_zero {c k : Nat} {S : Seeds} {j : Int} (h : column k S j = 0) :
    ∀ r b, ¬ seedAt c k S j r b := by
  rintro r b ⟨x, hx, _, t, he⟩
  exact List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h) x hx
    (column_witness he)

/-- In a singleton column every lifted seed has a fixed layer and row class. -/
theorem column_one {c k : Nat} {S : Seeds} {j : Int}
    (hk : 0 < k) (h : column k S j = 1) :
    ∃ (r : Int) (b : Bool), ∀ r' b', seedAt c k S j r' b' →
      b' = b ∧ ∃ t : Int, r' = r + t * (c : Int) := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
  have hm : x ∈ S.filter (inColumn k j) := by rw [hx]; simp
  have test := (List.mem_filter.mp hm).2
  rw [inColumn, beq_iff_eq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at test
  obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero test
  rw [Int.mul_comm] at hr
  refine ⟨r, x.2, ?_⟩
  rintro r' b' ⟨y, hy, eb, t, he⟩
  have hym : y ∈ S.filter (inColumn k j) :=
    List.mem_filter.mpr ⟨hy, column_witness he⟩
  rw [hx, List.mem_singleton] at hym
  subst y
  refine ⟨eb.symm, t, (Int.mul_eq_mul_right_iff (show (k : Int) ≠ 0 by omega)).mp ?_⟩
  rw [Int.add_mul]
  omega

end GP

/-! ## Windows -/

/-! # The forbidden words in the periodic column counts

The integer grid remembers every lift of every seed. All reasoning here
therefore applies even if some columns in a window coincide modulo k.
-/
namespace GP

variable {c k : Nat} {S : Seeds}

/-- Oriented column coordinates. Reversal changes the horizontal direction only. -/
def slot (i : Int) (rev : Bool) (j : Int) := if rev then i-j else i+j

private theorem slot_add (i : Int) (rev : Bool) (a b : Int) :
    slot (slot i rev a) rev b = slot i rev (a+b) := by
  cases rev <;> simp [slot] <;> omega

def Label (c k : Nat) (S : Seeds) (j R : Int) (u : Bool) :=
  ∀ r b, seedAt c k S j r b → b = u ∧ ∃ t : Int, r = R + t * (c : Int)

/-- Common proof for the empty, outer singleton and central singleton cases. -/
theorem short_forbidden (hc : 5 ≤ c) (pd : GridPD c k S) (i R : Int) (rev : Bool)
    (pat : ∀ j r b, 0 ≤ j → j < 3 → seedAt c k S (slot i rev j) r b →
      (b = false ∨ j = 1) ∧ ∃ t : Int, r = R + t * (c : Int)) : False := by
  obtain ⟨F, ⟨ok,ne⟩, h⟩ := short_rows hc
  apply strip_obstruction pd i R rev F ok ne
  intro j r b lo hi hs
  obtain ⟨kind,t,ht⟩ := pat j r b lo hi hs
  have he := h t
  rw [show r-R = 0+t*(c:Int) by omega]
  simp only [atRow, avoid3, Bool.and_eq_true] at he
  cases b with
  | false =>
    have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · exact he.1.1.1
    · exact he.1.1.2
    · exact he.1.2
  | true =>
    have hj : j = 1 := kind.resolve_left (by decide)
    subst j
    exact he.2

private theorem edge_inner (hc : 5 ≤ c) (pd : GridPD c k S)
    (i R : Int) (rev u : Bool) (lab : Label c k S (slot i rev 0) R u)
    (z1 : column k S (slot i rev 1) = 0)
    (z2 : column k S (slot i rev 2) = 0) : u = true := by
  cases u with
  | true => rfl
  | false =>
    exfalso
    apply short_forbidden hc pd i R rev
    intro j r b lo hi hs
    have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · obtain ⟨hb,hr⟩ := lab r b hs
      exact ⟨.inl hb,hr⟩
    · exact (column_zero z1 r b hs).elim
    · exact (column_zero z2 r b hs).elim

theorem no_empty (hc : 5 ≤ c) (pd : GridPD c k S) (i : Int)
    (z0 : column k S i = 0) (z1 : column k S (i+1) = 0)
    (z2 : column k S (i+2) = 0) : False := by
  apply short_forbidden hc pd i 0 false
  intro j r b lo hi hs
  have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · simp only [slot, Bool.false_eq_true, if_false, Int.add_zero] at hs
    exact (column_zero z0 r b hs).elim
  · exact (column_zero z1 r b hs).elim
  · exact (column_zero z2 r b hs).elim

theorem no_isolated (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S) (i : Int)
    (z0 : column k S i = 0) (m1 : column k S (i+1) = 1)
    (z2 : column k S (i+2) = 0) : False := by
  obtain ⟨R,_,lab⟩ := column_one (c := c) hk m1
  apply short_forbidden hc pd i R false
  intro j r b lo hi hs
  have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · simp only [slot, Bool.false_eq_true, if_false, Int.add_zero] at hs
    exact (column_zero z0 r b hs).elim
  · exact ⟨.inr rfl, (lab r b hs).2⟩
  · exact (column_zero z2 r b hs).elim

private theorem hit_label {F : Int → Nat} {R R₀ j r p : Int} {u b : Bool} {w : Nat}
    (lab : Label c k S j R u) (hs : seedAt c k S j r b)
    (h : AllLifts c (avoid w p u) F (R-R₀)) :
    atRow (avoid w p b) F (r-R₀) := by
  obtain ⟨rfl,t,ht⟩ := lab r b hs
  rw [show r-R₀ = R-R₀+t*(c:Int) by omega]
  exact h t

/-- The pattern 01100 in either horizontal orientation. -/
theorem no_pair (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S) (i : Int) (rev : Bool)
    (z0 : column k S (slot i rev 0) = 0)
    (m1 : column k S (slot i rev 1) = 1)
    (m2 : column k S (slot i rev 2) = 1)
    (z3 : column k S (slot i rev 3) = 0)
    (z4 : column k S (slot i rev 4) = 0) : False := by
  obtain ⟨R,u,lab₁⟩ := column_one (c := c) hk m1
  obtain ⟨T,v,lab₂⟩ := column_one (c := c) hk m2
  have iv : v = true := by
    apply edge_inner hc pd (slot i rev 2) T rev v
    · rw [slot_add]; exact lab₂
    · rw [slot_add]; exact z3
    · rw [slot_add]; exact z4
  subst v
  obtain ⟨F, ⟨ok,ne⟩, h1, h2⟩ := pair_rows hc u (T-R)
  apply strip_obstruction pd i R rev F ok ne
  intro j r b lo hi hs
  have split5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases split5 with rfl | rfl | rfl | rfl | rfl
  · exact (column_zero z0 r b hs).elim
  · apply hit_label (R := R) lab₁ hs
    rwa [Int.sub_self]
  · exact hit_label (R := T) lab₂ hs h2
  · exact (column_zero z3 r b hs).elim
  · exact (column_zero z4 r b hs).elim

/-- The pattern 0011100. Its extreme singletons must be inner. -/
theorem no_three (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S) (i : Int)
    (z0 : column k S i = 0) (z1 : column k S (i+1) = 0)
    (m2 : column k S (i+2) = 1) (m3 : column k S (i+3) = 1)
    (m4 : column k S (i+4) = 1) (z5 : column k S (i+5) = 0)
    (z6 : column k S (i+6) = 0) : False := by
  obtain ⟨R,u,lab₂⟩ := column_one (c := c) hk m2
  obtain ⟨T,v,lab₃⟩ := column_one (c := c) hk m3
  obtain ⟨U,w,lab₄⟩ := column_one (c := c) hk m4
  have iu : u = true := by
    apply edge_inner hc pd (i+2) R true u
    · simpa [slot, Label] using lab₂
    · simpa +arith [slot] using z1
    · simpa +arith [slot] using z0
  have iw : w = true := by
    apply edge_inner hc pd (i+4) U false w
    · simpa [slot, Label] using lab₄
    · simpa +arith [slot] using z5
    · simpa +arith [slot] using z6
  subst u
  subst w
  obtain ⟨F, ⟨ok,ne⟩, h2, h3, h4⟩ := three_rows hc v (T-R) (U-R)
  apply strip_obstruction pd i R false F ok ne
  intro j r b lo hi hs
  have split7 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases split7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Bool.false_eq_true, if_false, Int.add_zero] at hs
    exact (column_zero z0 r b hs).elim
  · exact (column_zero z1 r b hs).elim
  · apply hit_label (R := R) lab₂ hs
    rwa [Int.sub_self]
  · exact hit_label (R := T) lab₃ hs h3
  · exact hit_label (R := U) lab₄ hs h4
  · exact (column_zero z5 r b hs).elim
  · exact (column_zero z6 r b hs).elim

/-- The obstruction and discharging proof, without a lower cutoff on strip width. -/
theorem grid_lower (hc : 5 ≤ c) (hk : 2 ≤ k) (T : Seeds)
    (pd : GridPD c k T) : 2*k ≤ 3*T.length := by
  have pos : 0 < k := by omega
  rw [← column_sum k pos T]
  apply charge k pos (column k T) (column_period k T)
    (no_empty hc pd) (no_isolated hc pos pd) _ _ (no_three hc pos pd)
  · intro i
    simpa [slot] using no_pair hc pos pd i false
  · intro i z0 z1 m2 m3 z4
    apply no_pair hc pos pd (i+4) true
    · simpa +arith [slot] using z4
    · simpa +arith [slot] using m3
    · simpa +arith [slot] using m2
    · simpa +arith [slot] using z1
    · simpa +arith [slot] using z0

end GP

/-! ## Run -/

/-! # Occupied runs and their charges

This is the run argument of the manuscript. A second proof in Charge.lean
uses a bounded potential and requires no chosen decomposition of the cycle.
-/

namespace GP

variable {c k : Nat} {S : Seeds}

/-- Sum the counts of ℓ consecutive columns beginning at the integer i. -/
def runSum (k : Nat) (S : Seeds) (i : Int) (ℓ : Nat) : Nat :=
  ((List.range ℓ).map (fun h : Nat => column k S (i + h))).sum

private theorem runSum_succ (i : Int) (ℓ : Nat) :
    runSum k S i (ℓ+1) = column k S i + runSum k S (i+1) ℓ := by
  unfold runSum
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp +arith only [Function.comp_def, Int.natCast_succ, Int.natCast_zero]

private theorem runSum_add (i : Int) (ℓ m : Nat) :
    runSum k S i (ℓ+m) = runSum k S i ℓ + runSum k S (i+ℓ) m := by
  induction ℓ generalizing i with
  | zero => simp [runSum]
  | succ ℓ ih =>
    rw [Nat.succ_add, runSum_succ, ih, runSum_succ, Nat.add_assoc]
    rw [show i+1+(ℓ : Int) = i+↑(ℓ+1 : Nat) by omega]

/-- Every occupied column contributes at least one seed. -/
theorem occupied_sum (i : Int) (ℓ : Nat)
    (occ : ∀ h : Nat, h < ℓ → 0 < column k S (i+h)) : ℓ ≤ runSum k S i ℓ := by
  induction ℓ generalizing i with
  | zero => exact Nat.zero_le _
  | succ ℓ ih =>
    have h₀ : 0 < column k S i := by simpa using occ 0 (by omega)
    have htail := ih (i+1) (by
      intro h hh
      rw [show i + 1 + (h : Int) = i + ↑(h+1 : Nat) by omega]
      exact occ _ (by omega))
    rw [runSum_succ]
    omega

/-- Occupied columns with one or two consecutive zeros on each side.
The two gaps may be different lifts of the very same cyclic gap. -/
structure OccupiedRun (k : Nat) (S : Seeds) (i : Int) (ℓ a b : Nat) : Prop where
  positive : 0 < ℓ
  before : 1 ≤ a ∧ a ≤ 2
  after : 1 ≤ b ∧ b ≤ 2
  occ : ∀ h : Nat, h < ℓ → 0 < column k S (i+h)
  zerosLeft : ∀ h : Nat, 1 ≤ h → h ≤ a → column k S (i-h) = 0
  zerosRight : ∀ h : Nat, h < b → column k S (i+ℓ+h) = 0

/-- The manuscript's local inequality, with both adjacent gaps charged. -/
theorem run_inequality (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S)
    {i : Int} {ℓ a b : Nat} (run : OccupiedRun k S i ℓ a b) :
    2*ℓ+a+b ≤ 3*runSum k S i ℓ := by
  obtain ⟨len,ha,hb,occ,zl,zr⟩ := run
  have large := occupied_sum i ℓ occ
  by_cases enough : 4 ≤ ℓ
  · omega
  have lhs : column k S (i-1) = 0 := by simpa using zl 1 (by decide) ha.1
  have rhs : column k S (i+ℓ) = 0 := by simpa using zr 0 hb.1
  have lhs' (h : a = 2) : column k S (i-2) = 0 := by simpa using zl 2 (by decide) (by omega)
  have rhs' (h : b = 2) : column k S (i+ℓ+1) = 0 := by simpa using zr 1 (by omega)
  have single : runSum k S i ℓ = ℓ → ∀ h : Nat, h < ℓ → column k S (i+h) = 1 := by
    intro he h hh
    have hh₀ := occ h hh
    have pre := occupied_sum i h (fun t ht => occ t (by omega))
    have post := occupied_sum (k := k) (S := S) (i+h+1) (ℓ-(h+1)) (by
      intro t ht
      rw [show i+↑h+1+↑t = i+↑(h+1+t : Nat) by omega]
      exact occ _ (by omega))
    have split := runSum_add (k := k) (S := S) i h (ℓ-(h+1)+1)
    rw [show h + (ℓ-(h+1)+1) = ℓ by omega, runSum_succ] at split
    omega
  by_cases sparse : runSum k S i ℓ = ℓ
  · have one := single sparse
    have first : column k S i = 1 := by simpa using one 0 len
    rcases (show ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 by omega) with rfl | rfl | rfl
    · exfalso
      apply no_isolated hc hk pd (i-1) lhs
      · simpa +arith using first
      · simpa +arith using rhs
    · have second : column k S (i+1) = 1 := by simpa using one 1 (by decide)
      by_cases rightLong : b = 2
      · exfalso
        apply no_pair hc hk pd (i-1) false
        · simpa +arith [slot] using lhs
        · simpa +arith [slot] using first
        · simpa +arith [slot] using second
        · simpa +arith [slot] using rhs
        · simpa +arith [slot] using rhs' rightLong
      by_cases leftLong : a = 2
      · exfalso
        apply no_pair hc hk pd (i+2) true
        · simpa +arith [slot] using rhs
        · simpa +arith [slot] using second
        · simpa +arith [slot] using first
        · simpa +arith [slot] using lhs
        · simpa +arith [slot] using lhs' leftLong
      omega
    · by_cases bothLong : a = 2 ∧ b = 2
      · exfalso
        apply no_three hc hk pd (i-2) (lhs' bothLong.1)
        · simpa +arith using lhs
        · simpa +arith using first
        · simpa +arith using one 1 (by decide)
        · simpa +arith using one 2 (by decide)
        · simpa +arith using rhs
        · simpa +arith using rhs' bothLong.2
      omega
  omega

/-- Consecutive runs. The following gap of each run is the preceding gap
of its successor. The total width d includes the last gap, but excludes
the initial gap. The parameters a and z are those initial and final gaps. -/
inductive RunChain (k : Nat) (S : Seeds) : Int → Nat → Nat → Nat → Prop where
  | nil {i : Int} {a : Nat} : RunChain k S i a 0 a
  | cons {i : Int} {a ℓ b d z : Nat} :
      OccupiedRun k S i ℓ a b →
      RunChain k S (i+↑(ℓ+b : Nat)) b d z →
      RunChain k S i a (ℓ+b+d) z

/-- Every interior gap is counted twice. The uncancelled terms are
exactly the initial and final gaps. -/
theorem chain_inequality (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S)
    {i : Int} {a d z : Nat} (chain : RunChain k S i a d z) :
    2*d+a ≤ 3*runSum k S i d + z := by
  induction chain with
  | nil => simp [runSum]
  | @cons i a ℓ b d z run _ ih =>
    have h := run_inequality hc hk pd run
    rw [runSum_add i (ℓ+b) d, runSum_add i ℓ b]
    omega

/-- Closing a chain over a full period cancels the last gap, including
the case of a single run. The starting column can be any representative. -/
theorem cyclic_run_bound (hc : 5 ≤ c) (hk : 0 < k) (pd : GridPD c k S)
    (i a : Nat) (chain : RunChain k S i a k a) : 2*k ≤ 3*S.length := by
  have h := chain_inequality hc hk pd chain
  have periodic : runSum k S k i = runSum k S 0 i := by
    have eq (j : Nat) : column k S (↑k + ↑j) = column k S (0 + ↑j) := by
      rw [Int.add_comm, column_period, Int.zero_add]
    simp only [runSum, eq]
  have sum := runSum_add (k := k) (S := S) 0 i k
  rw [Nat.add_comm, runSum_add 0 k i, Int.zero_add, Int.zero_add, periodic] at sum
  have zero : runSum k S 0 k = S.length := by
    simpa only [runSum, Int.zero_add] using column_sum k hk S
  omega

end GP

/-! ## Decomposition -/

/-! # Constructing the cyclic run decomposition

The only facts used to partition a nonconstant column sequence are periodicity
and the impossibility of three consecutive zeros. The run inequalities then
give a second proof of the global lower bound, independent of the suffix credits.
-/

namespace GP

variable {c k : Nat} {S : Seeds}

def Begins (k : Nat) (S : Seeds) (i : Int) : Prop :=
  0 < column k S i ∧ column k S (i-1) = 0

/-- At the beginning of a run this is the length of the preceding gap. -/
def gapAt (k : Nat) (S : Seeds) (i : Int) : Nat :=
  if column k S (i-2) = 0 then 2 else 1

private theorem left_gap {i : Int} (start : Begins k S i) :
    (1 ≤ gapAt k S i ∧ gapAt k S i ≤ 2) ∧
    ∀ h : Nat, 1 ≤ h → h ≤ gapAt k S i → column k S (i-h) = 0 := by
  unfold gapAt
  split
  · rename_i h₂
    refine ⟨by decide, ?_⟩
    intro h lo hi
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
    · exact start.2
    · exact h₂
  · refine ⟨by decide, ?_⟩
    intro h lo hi
    rw [show h = 1 by omega]
    exact start.2

/-- After an empty column, the next occupied column is at distance one or
two. If the empty column starts a gap, that distance is the entire gap. -/
private theorem next_start (hc : 5 ≤ c) (pd : GridPD c k S) (j : Int)
    (empty : column k S j = 0) :
    ∃ b : Nat, (1 ≤ b ∧ b ≤ 2) ∧ Begins k S (j+b) ∧
      (∀ h : Nat, h < b → column k S (j+h) = 0) ∧
      (0 < column k S (j-1) → gapAt k S (j+b) = b) := by
  by_cases second : column k S (j+1) = 0
  · have nz := no_empty hc pd j empty second
    refine ⟨2, by decide, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero nz
    · simpa +arith using second
    · intro h hi
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · simpa using empty
      · exact second
    · intro _
      unfold gapAt
      rw [show j+↑(2:Nat)-2 = j by omega, if_pos empty]
  · refine ⟨1, by decide, ⟨Nat.pos_of_ne_zero second, ?_⟩, ?_, ?_⟩
    · simpa +arith using empty
    · intro h hi
      rw [show h = 0 by omega]
      simpa using empty
    · intro prev
      unfold gapAt
      rw [show j+↑(1:Nat)-2 = j-1 by omega, if_neg (Nat.ne_of_gt prev)]

/-- The first zero ends the positive prefix. A zero is known to occur
because the far endpoint is itself a run start. -/
private theorem first_gap {i : Int} {d : Nat} (hd : 0 < d)
    (start : Begins k S i) (last : Begins k S (i+d)) :
    ∃ ℓ : Nat, 0 < ℓ ∧ ℓ < d ∧ column k S (i+ℓ) = 0 ∧
      ∀ h : Nat, h < ℓ → 0 < column k S (i+h) := by
  have someZero : ∃ h : Nat, h < d ∧ column k S (i+h) = 0 := by
    refine ⟨d-1, by omega, ?_⟩
    rw [show i + ↑(d-1 : Nat) = i + ↑d - 1 by omega]
    exact last.2
  obtain ⟨ℓ, lt, zero⟩ := someZero
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    by_cases earlier : ∃ h : Nat, h < ℓ ∧ column k S (i+h) = 0
    · obtain ⟨h,hh,hz⟩ := earlier
      exact ih h hh (by omega) hz
    · have pos : 0 < ℓ := by
        by_cases h : ℓ = 0
        · rw [h] at zero
          have hz : column k S i = 0 := by simpa using zero
          exact (Nat.ne_of_gt start.1 hz).elim
        · omega
      exact ⟨ℓ,pos,lt,zero,fun h hh =>
        Nat.pos_of_ne_zero (fun hz => earlier ⟨h,hh,hz⟩)⟩

/-- Partition the interval between consecutive or nonconsecutive run starts.
The recursive call deletes the first full run and its following gap. -/
private theorem partition_interval (hc : 5 ≤ c) (pd : GridPD c k S)
    (i : Int) (d : Nat) (start : Begins k S i) (last : Begins k S (i+d)) :
    RunChain k S i (gapAt k S i) d (gapAt k S (i+d)) := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases hzero : d = 0
    · subst d
      rw [show i + ↑(0 : Nat) = i by omega]
      exact .nil
    obtain ⟨ℓ, pos, lt, zero, occ⟩ := first_gap (by omega) start last
    obtain ⟨b, bounds, fresh, zeros, gap⟩ := next_start hc pd (i+ℓ) zero
    have prev : 0 < column k S (i+ℓ-1) := by
      rw [show i+ℓ-1 = i + ↑(ℓ-1 : Nat) by omega]
      exact occ _ (by omega)
    have fit : ℓ+b ≤ d := by
      by_cases over : d < ℓ+b
      · have hz := zeros (d-ℓ) (by omega)
        rw [show i+↑ℓ+↑(d-ℓ : Nat) = i+↑d by omega] at hz
        exact (Nat.ne_of_gt last.1 hz).elim
      · omega
    obtain ⟨bounds', zeros'⟩ := left_gap start
    have run : OccupiedRun k S i ℓ (gapAt k S i) b :=
      ⟨pos, bounds', bounds, occ, zeros', zeros⟩
    have endEq : i+↑ℓ+↑b+↑(d-(ℓ+b) : Nat) = i+↑d := by omega
    have tail := ih (d-(ℓ+b)) (by omega) (i+ℓ+b) fresh (by rwa [endEq])
    rw [gap prev, endEq, show i+↑ℓ+↑b = i+↑(ℓ+b : Nat) by omega] at tail
    have whole := RunChain.cons run tail
    rw [show ℓ+b+(d-(ℓ+b)) = d by omega] at whole
    exact whole

/-- If some canonical or nonnegative lifted column is empty, the periodic
sequence can be partitioned into complete runs with equal first and last gaps. -/
theorem cyclic_decomposition (hc : 5 ≤ c) (pd : GridPD c k S)
    (empty : ∃ j : Nat, column k S j = 0) :
    ∃ i a : Nat, RunChain k S i a k a := by
  obtain ⟨j,hj⟩ := empty
  obtain ⟨b,_,start,_,_⟩ := next_start hc pd j hj
  let i := j + b
  have first : Begins k S i := by
    unfold i
    rw [Int.natCast_add]
    exact start
  have last : Begins k S (↑i+↑k) := by
    unfold Begins
    rw [column_period, show ↑i+↑k-1 = (i : Int)-1+↑k by omega, column_period]
    exact first
  have chain := partition_interval hc pd i k first last
  have same : gapAt k S (↑i+↑k) = gapAt k S i := by
    unfold gapAt
    rw [show ↑i+↑k-2 = (i : Int)-2+↑k by omega, column_period]
  rw [same] at chain
  exact ⟨i,_,chain⟩

/-- The global lower bound obtained solely from run discharging. -/
theorem grid_lower_runs (hc : 5 ≤ c) (hk : 2 ≤ k) (T : Seeds)
    (pd : GridPD c k T) : 2*k ≤ 3*T.length := by
  have pos : 0 < k := by omega
  by_cases empty : ∃ j : Nat, column k T j = 0
  · obtain ⟨i,a,chain⟩ := cyclic_decomposition hc pd empty
    exact cyclic_run_bound hc pos pd i a chain
  · have all : k ≤ runSum k T 0 k := by
      apply occupied_sum
      intro h _
      rw [Int.zero_add]
      exact Nat.pos_of_ne_zero (fun hz => empty ⟨h,hz⟩)
    have total : runSum k T 0 k = T.length := by
      simpa only [runSum, Int.zero_add] using column_sum k pos T
    omega

end GP

/-! ## Petersen -/

/-! # Zhao–Shan–Kang, Conjecture 9 (p. 711)

For natural k, (2*k+2)/3 is the ceiling of 2k/3. The upper endpoint
(2*k+4)/3 is the ceiling of (2k+2)/3. Division here is natural division.
-/

namespace GP

/-- The lower bound for each individual finite power-dominating set. -/
theorem seed_bound (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k)
    (S : List (Vertex (c*k))) (hp : PowerDominates k S) : 2*k ≤ 3*S.length := by
  simpa only [seedRepresentatives, List.length_map] using
    grid_lower hc hk _ (finite_to_grid hc hk hp)

/-- The missing inequality of the source manuscript. -/
theorem lower_bound (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k) :
    (2*k+2)/3 ≤ gammaP (c*k) k :=
  finite_lower c k hc hk (grid_lower hc hk)

/-- The original small-step reduction, supplied only with the large-step result. -/
theorem lower_via_cover (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k) :
    2*k ≤ 3 * gammaP (c*k) k := by
  apply Cover.reduce_small c k hc hk
  intro m hm
  have large := finite_lower c m hc (by omega) (grid_lower_runs hc (by omega))
  omega

/-- Characterization of the natural ceiling used in both endpoints. -/
theorem ceil_thirds (m u : Nat) : (m+2)/3 ≤ u ↔ m ≤ 3*u := by omega

/-- Both endpoints of the interval, proved without an assumed upper bound. -/
theorem interval (c k : Nat) (hc : 5 ≤ c) (hk : 2 ≤ k) :
    (2*k+2)/3 ≤ gammaP (c*k) k ∧ gammaP (c*k) k ≤ (2*k+4)/3 :=
  ⟨lower_bound c k hc hk, upper_bound (Nat.mul_pos (by omega) (by omega)) hk⟩

/-- Original two-case statement, with all parameters universally quantified. -/
theorem conjecture9 : ∀ c k : Nat, 5 ≤ c → 2 ≤ k →
    (2*k % 3 = 1 → gammaP (c*k) k = (2*k+2)/3) ∧
    (2*k % 3 = 0 ∨ 2*k % 3 = 2 →
      gammaP (c*k) k = (2*k+2)/3 ∨ gammaP (c*k) k = (2*k+2)/3 + 1) := by
  intro c k hc hk
  have lo := lower_via_cover c k hc hk
  have hi := upper_bound (n := c*k) (Nat.mul_pos (by omega) (by omega)) hk
  omega

end GP

namespace GP

/-- For P(ck,k), the minimum is attained. It equals the ceiling of 2k/3
in residue class 1 of 2k modulo 3 and is that ceiling or one higher otherwise. -/
theorem powerDomination : ∀ c k : Nat, 5 ≤ c → 2 ≤ k →
    ∃ m : Nat, Attained (c*k) k m ∧ (∀ t, Attained (c*k) k t → m ≤ t) ∧
      (2*k % 3 = 1 → m = (2*k+2)/3) ∧
      (2*k % 3 = 0 ∨ 2*k % 3 = 2 → m = (2*k+2)/3 ∨ m = (2*k+2)/3 + 1) := by
  intro c k hc hk
  exact ⟨gammaP (c*k) k, (gammaP_spec (c*k) k).1,
    (gammaP_spec (c*k) k).2, conjecture9 c k hc hk⟩
end GP

#print axioms GP.powerDomination

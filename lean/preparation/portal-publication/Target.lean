import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Lattice.Nat

/-- Advance one position, wrapping from the last position to the first. -/
def DPGirth.cyclicSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The lists and incidences of a cyclic sequence. For an injective edge map,
distinct edge indices give distinct edge sets. Edge `i` joins positions `i`
and `cyclicSucc i`, a cyclic shift of the indexing on page 2 of the paper. -/
structure DPGirth.CycleData {V E : Type*} (edges : E → Finset V) (n : ℕ) where
  vertices : Fin n → V
  edgeIndices : Fin n → E
  vertices_injective : Function.Injective vertices
  edgeIndices_injective : Function.Injective edgeIndices
  incidence (i : Fin n) :
    vertices i ∈ edges (edgeIndices i) ∧ vertices (DPGirth.cyclicSucc i) ∈ edges (edgeIndices i)

/-- A Berge cycle has at least two steps. At length one the two positions in
the incidence formula on page 2 coincide, so that formula alone admits a
singleton sequence on any incident vertex and edge. -/
def DPGirth.HasBergeCycle {V E : Type*} (edges : E → Finset V) (n : ℕ) : Prop :=
  2 ≤ n ∧ Nonempty (DPGirth.CycleData edges n)

/-- A finite girth is an attained minimum of the Berge cycle lengths. -/
def DPGirth.HasBergeGirth {V E : Type*} (edges : E → Finset V) (girth : ℕ) : Prop :=
  DPGirth.HasBergeCycle edges girth ∧ ∀ n : ℕ, DPGirth.HasBergeCycle edges n → girth ≤ n

/-- A finite simple hypergraph on a nonempty finite vertex type, with an
injective indexing of its edge set. Finiteness and nonemptiness are imposed
on the types in the universal claim. -/
structure CuiWanDong.Hypergraph (V E : Type) where
  edge : E → Finset V
  edge_injective : Function.Injective edge
  edge_card_ge_two : ∀ e, 2 ≤ (edge e).card

/-- The paper's label set ⟦k⟧. -/
abbrev CuiWanDong.PaperColor (k : ℕ) := {i : ℕ // 1 ≤ i ∧ i ≤ k}

/-- The forbidden partial maps on one edge. Because they have the same
domain, graph disjointness is equivalent to distinct values at every
vertex of that domain for any two distinct maps. -/
structure CuiWanDong.EdgeMatching {V : Type} (s : Finset V) (k : ℕ) where
  forbidden : Finset (↥s → CuiWanDong.PaperColor k)
  disjoint : ∀ ⦃f g⦄, f ∈ forbidden → g ∈ forbidden → ∀ v, f v = g v → f = g

variable {V E : Type} (H : CuiWanDong.Hypergraph V E)

abbrev CuiWanDong.Hypergraph.Cover (k : ℕ) := (e : E) → CuiWanDong.EdgeMatching (H.edge e) k

def CuiWanDong.Hypergraph.Proper {k : ℕ} (f : V → CuiWanDong.PaperColor k) : Prop :=
  ∀ e, ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, f u ≠ f v

def CuiWanDong.Hypergraph.Allowed {k : ℕ} (M : H.Cover k) (f : V → CuiWanDong.PaperColor k) : Prop :=
  ∀ e, (fun v : ↥(H.edge e) => f v.val) ∉ (M e).forbidden

noncomputable def CuiWanDong.Hypergraph.properCard (k : ℕ) : ℕ := Nat.card {f // H.Proper (k := k) f}

noncomputable def CuiWanDong.Hypergraph.coverCard {k : ℕ} (M : H.Cover k) : ℕ := Nat.card {f // H.Allowed M f}

/-- The DP color function is the minimum over all edge-wise matchings. -/
noncomputable def CuiWanDong.Hypergraph.dpCard (k : ℕ) : ℕ := sInf (Set.range (H.coverCard (k := k)))

/-- The affirmative assertion in Cui, Wan and Dong, Problem 1 (arXiv:2602.06747v1,
p. 2). The threshold is positive, so the natural numbers above it are exactly
the integers above it. -/
def wishpool_target_prop : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] [Nonempty V]
      (H : CuiWanDong.Hypergraph V E) (g : ℕ),
    DPGirth.HasBergeGirth H.edge g → Even g →
      ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, H.dpCard k < H.properCard k

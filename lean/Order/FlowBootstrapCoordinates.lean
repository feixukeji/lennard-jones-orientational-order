import Order.FlowBootstrapTree

/-! Tree-normalized coordinates of the flow at a fixed period. The
index type allows the number of particles to vary. Only the retained bits
are needed to test a period bound. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.FlowBootstrap
open Concrete StrongFlow

structure Index (r : Run) (j : ℕ) (p : Period) (n : ℕ) where
  lo : 1 ≤ n
  hi : n ≤ 7
  k : ℕ
  x : Fin k → Plane
  σ : Fin k → Bits
  o : Fin n → Op k
  ok : allowed r.a.η p x o
  bits : ∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j

def Trim (r : Run) (j : ℕ) (p : Period) (V : Correction) :=
  ∀ X, V p X = V p (keepBits (r.a.topBit j) X)

structure Control (r : Run) (j : ℕ) (p : Period) : Prop where
  hp : r.a.radius j ≤ p.L
  sol : solves r j (r.flow j)
  strong : strongFlow r j p
  source : sources r j p
  pos : ∀ n, 0 < expense r j n
  init : ∀ n, 1 ≤ n → n ≤ 7 → periodOp r p (r.U j) n (r.size j n)
  cut : ∀ t, Trim r j p (r.flow j t)

variable {r : Run} {j n : ℕ} {p : Period} {V : Correction} {b s t : ℝ}

namespace Index

variable (i : Index r j p n)

def weight := tree p i.x i.o

lemma positive : 0 < i.weight := by
  obtain ⟨d, hd, lower⟩ := tree_lower p
  exact hd.trans_le (lower n i.lo i.hi i.k i.x i.o)

def read (V : Correction) :=
  mixed (List.ofFn i.o) (sector p V i.σ) i.x Finset.univ / i.weight

def value (t : ℝ) := i.read (r.flow j t)
def speed (t : ℝ) := i.read (rateField r j t)

lemma read_le (h : periodOp r p V n b) : |i.read V| ≤ b := by
  rw [read, abs_div, abs_of_pos i.positive]
  exact (div_le_iff₀ i.positive).mpr (h i.k i.x i.σ i.o i.ok)

lemma start (h : Control r j p) : |i.value 0| ≤ r.size j n := by
  rw [value, h.sol.1]
  exact i.read_le (h.init n i.lo i.hi)

lemma derivative (h : Control r j p) (ht : t ∈ time) :
    HasDerivWithinAt i.value (i.speed t) time t := by
  obtain ⟨_, _, flow⟩ := h.strong
  exact (flow _ i.x i.σ i.ok.1 i.bits (List.ofFn i.o)
    (by simpa using i.hi) t ht).1.div_const i.weight

-- Subtraction of two corrections commutes with a mixed word here because
-- all faces have seven continuous derivatives on the separated domain.
private lemma smooth (h : Control r j p) (ht : t ∈ time) :
    Thin.SmoothOn 7 (SectorSpace.domain r p i.k) (sector p (r.flow j t) i.σ) := by
  intro A x hx
  let e := Thin.restrictIdx A
  have inj : Function.Injective e := Thin.restrict_inj A
  have sm := (h.sol.2 p h.hp).2.1 t ht _ (x ∘ e) (i.σ ∘ e)
    (fun a l ne => hx _ _ (inj.ne ne)) (fun a => i.bits (e a))
  have res : ContDiff ℝ 7 (fun y : Sector i.k => y ∘ e) :=
    contDiff_pi.mpr fun _ => contDiff_apply _ _ _
  simp_rw [← Thin.restrict_full_sector p (r.flow j t) i.σ _ A]
  exact (sm.comp x (f := fun y : Sector i.k => y ∘ e) res.contDiffAt).contDiffWithinAt

lemma increment (h : Control r j p) (ht : t ∈ time) :
    i.read (r.flow j t - r.U j) = i.value t - i.value 0 := by
  rw [← h.sol.1, value, value, read, read, read, ← sub_div]
  exact congrArg (· / i.weight)
    (Thin.mixed_sub (SectorSpace.domain_open r p i.k) (i.smooth h ht)
      (i.smooth h (left_mem_Icc.mpr zero_le_one)) (List.ofFn i.o)
      (by simpa using i.hi) i.ok.1 Finset.univ)

end Index

lemma of_read (cut : Trim r j p V) (lo : 1 ≤ n) (hi : n ≤ 7)
    (h : ∀ i : Index r j p n, |i.read V| ≤ b) : periodOp r p V n b := by
  intro k x σ o ok
  let τ := fun a => (σ a).filter (· ≤ r.a.topBit j)
  let i : Index r j p n :=
    ⟨lo, hi, k, x, τ, o, ok, fun _ _ h => (Finset.mem_filter.mp h).2⟩
  have eq : sector p V σ = sector p V τ := by
    funext y A
    unfold sector
    rw [cut, keep_sector]
  have u := h i
  rw [Index.read, abs_div, abs_of_pos i.positive] at u
  rw [eq]
  exact (div_le_iff₀ i.positive).mp u

lemma Control.of_value (h : Control r j p) (lo : 1 ≤ n) (hi : n ≤ 7)
    (g : ∀ i : Index r j p n, |i.value t| ≤ b) : periodOp r p (r.flow j t) n b :=
  of_read (h.cut t) lo hi g

lemma Control.of_increment (h : Control r j p) (ht : t ∈ time) (lo : 1 ≤ n) (hi : n ≤ 7)
    (g : ∀ i : Index r j p n, |i.value t - i.value 0| ≤ b) :
    periodOp r p (r.flow j t - r.U j) n b := by
  have cut : Trim r j p (r.flow j t - r.U j) := by
    rw [← h.sol.1]
    exact fun X => congrArg₂ (· - ·) (h.cut t X) (h.cut 0 X)
  exact of_read cut lo hi fun i => by rw [i.increment h ht]; exact g i

lemma Control.uniform (h : Control r j p) :
    ∃ L : ℝ, 0 < L ∧ ∀ n (i : Index r j p n), ∀ s ∈ time, ∀ t ∈ time,
      |i.value t - i.value s| ≤ L * |t-s| := by
  obtain ⟨K, hK, flow⟩ := h.strong
  obtain ⟨d, hd, lower⟩ := tree_lower p
  refine ⟨K/d, div_pos (zero_lt_one.trans_le hK) hd, fun n i s hs t ht => ?_⟩
  have bound (u) (hu : u ∈ time) : ‖i.speed u‖ ≤ K/d := by
    rw [Real.norm_eq_abs, Index.speed, Index.read, abs_div, abs_of_pos i.positive]
    exact div_le_div₀ (zero_le_one.trans hK) (flow _ i.x i.σ i.ok.1 i.bits (List.ofFn i.o)
      (by simpa using i.hi) u hu).2 hd
      (lower n i.lo i.hi i.k i.x i.o)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := i.speed) (fun _ hu => i.derivative h hu) bound hs ht

end Orient.Evo.FlowBootstrap

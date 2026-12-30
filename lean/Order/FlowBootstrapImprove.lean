import Order.FlowBootstrapCoordinates

/-! Improvement on a closed time prefix. Orders below seven use the
mean value theorem. At order seven both signs and all labelled sectors
participate in the same comparison. -/
noncomputable section
open LJ Set Filter Topology
namespace Orient.Evo.FlowBootstrap
open Concrete StrongFlow

variable {r : Run} {j n : ℕ} {p : Period} {s t : ℝ}

private lemma prefix_comparison {ι : Type} {f d : ι → ℝ → ℝ} {B M K E : ℝ}
    (hs : s ∈ time)
    (der : ∀ i, ∀ t ∈ time, HasDerivWithinAt (f i) (d i t) time t)
    (init : ∀ i, f i 0 ≤ B)
    (bound : ∀ i, ∀ t ∈ Icc 0 s, f i t ≤ M) (hk : 0 ≤ K) (he : 0 ≤ E)
    (step : ∀ t ∈ Icc 0 s, ∀ S : ℝ, (∀ i, f i t ≤ S) →
      ∀ i, d i t ≤ K * (S - f i t) + E) :
    ∀ i, f i s ≤ B + E := by
  have scale : MapsTo (fun t => s*t) time (Icc 0 s) :=
    fun _ ht => ⟨mul_nonneg hs.1 ht.1, mul_le_of_le_one_right hs.1 ht.2⟩
  have maps : MapsTo (fun t => s*t) time time :=
    fun _ ht => Icc_subset_Icc_right hs.2 (scale ht)
  have scaled (i) (t) (ht : t ∈ time) :
      HasDerivWithinAt (fun u => f i (s*u)) (d i (s*t)*s) time t := by
    have lin := (hasDerivWithinAt_id t time).const_mul s
    rw [mul_one] at lin
    exact (der i _ (maps ht)).comp t lin maps
  have compare (t) (ht : t ∈ time) (S : ℝ) (up : ∀ i, f i (s*t) ≤ S) (i) :
      d i (s*t)*s ≤ K*s*(S-f i (s*t)) + E := by
    refine (mul_le_mul_of_nonneg_right (step _ (scale ht) S up i) hs.1).trans ?_
    rw [add_mul, mul_right_comm K]
    exact add_le_add le_rfl (mul_le_of_le_one_right he hs.2)
  have h := source_bound (f := fun i t => f i (s*t)) (d := fun i t => d i (s*t)*s)
    scaled (B := B) (fun i => by simpa using init i)
    ⟨M, fun i _ ht => bound i _ (scale ht)⟩ (mul_nonneg hk hs.1) he compare
  exact fun i => by simpa using h i 1 (right_mem_Icc.mpr zero_le_one)

def Prefix (r : Run) (j : ℕ) (p : Period) (s : ℝ) :=
  ∀ t ∈ Icc 0 s, working r j p t

def Improved (r : Run) (j : ℕ) (p : Period) (s : ℝ) :=
  (∀ n, n ≤ 6 → ∀ i : Index r j p n, |i.value s - i.value 0| ≤ expense r j n) ∧
    ∀ n, ∀ i : Index r j p n, |i.value s| ≤ r.size j n + expense r j n

lemma Control.low (h : Control r j p) (hs : s ∈ time) (good : Prefix r j p s)
    (hn : n ≤ 6) (i : Index r j p n) : |i.value s - i.value 0| ≤ expense r j n := by
  obtain ⟨_, _, source⟩ := h.source
  have sub : Icc 0 s ⊆ time := Icc_subset_Icc_right hs.2
  have bound (t) (ht : t ∈ Icc 0 s) : ‖i.speed t‖ ≤ expense r j n := by
    have d := (source t (sub ht) (good t ht) n i.lo i.hi _ i.x i.σ i.o i.ok i.bits).1 hn
    rw [Real.norm_eq_abs, Index.speed, Index.read, abs_div, abs_of_pos i.positive]
    exact (div_le_iff₀ i.positive).mpr d
  have e := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := i.speed) (fun _ ht => (i.derivative h (sub ht)).mono sub) bound
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at e
  exact e.trans (mul_le_of_le_one_right (h.pos n).le hs.2)

private abbrev Signed (r : Run) (j : ℕ) (p : Period) :=
  Index r j p 7 × {z : ℝ // |z| = 1}

private def signed (i : Signed r j p) (t : ℝ) := i.2.val * i.1.value t

private lemma signed_le (i : Signed r j p) (t : ℝ) : signed i t ≤ |i.1.value t| := by
  apply (le_abs_self _).trans
  rw [signed, abs_mul, i.2.property, one_mul]

private lemma both_signs {S : ℝ} (h : ∀ i : Signed r j p, signed i t ≤ S)
    (i : Index r j p 7) : |i.value t| ≤ S := by
  rw [abs_le]
  have a := h (i, ⟨-1, by norm_num⟩)
  have b := h (i, ⟨1, by norm_num⟩)
  simp only [signed, neg_mul, one_mul] at a b
  exact ⟨neg_le.mp a, b⟩

lemma Control.high (h : Control r j p) (hs : s ∈ time) (good : Prefix r j p s) :
    ∀ i : Index r j p 7, |i.value s| ≤ r.size j 7 + expense r j 7 := by
  obtain ⟨K, hk, source⟩ := h.source
  have sub : Icc 0 s ⊆ time := Icc_subset_Icc_right hs.2
  let d (i : Signed r j p) (t : ℝ) := i.2.val * i.1.speed t
  have der (i : Signed r j p) (t) (ht : t ∈ time) :
      HasDerivWithinAt (signed i) (d i t) time t :=
    (i.1.derivative h ht).const_mul i.2.val
  have bound (i : Signed r j p) (t) (ht : t ∈ Icc 0 s) :
      signed i t ≤ r.size j 7 + 2 * expense r j 7 :=
    (signed_le i t).trans (i.1.read_le ((good t ht).2 7 (by decide) le_rfl))
  refine both_signs (prefix_comparison hs der
    (fun i => (signed_le i 0).trans (i.1.start h)) bound hk (h.pos 7).le ?_)
  intro t ht S up a
  obtain ⟨i, z⟩ := a
  have nn : 0 ≤ S := (abs_nonneg _).trans (both_signs up i)
  have all := h.of_value (by decide : 1 ≤ 7) le_rfl (both_signs up)
  have e := (source t (sub ht) (good t ht) 7 i.lo i.hi _ i.x i.σ i.o i.ok i.bits).2
    rfl S nn all z.val z.property
  change z.val * i.speed t ≤ K * (S - z.val * i.value t) + expense r j 7
  rw [Index.speed, Index.value, Index.read, Index.read, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ i.positive).mpr
  rw [add_mul, mul_assoc K, sub_mul, div_mul_cancel₀ _ i.positive.ne']
  exact e

lemma Control.improve (h : Control r j p) (hs : s ∈ time) (good : Prefix r j p s) :
    Improved r j p s := by
  refine ⟨fun _ hn => h.low hs good hn, fun n i => ?_⟩
  by_cases hn : n ≤ 6
  · have le := add_le_add (h.low hs good hn i) (i.start h)
    rw [add_comm (expense r j n)] at le
    simpa only [sub_add_cancel] using (abs_add_le _ _).trans le
  have eq : n = 7 := by have := i.hi; omega
  subst n
  exact h.high hs good i

end Orient.Evo.FlowBootstrap

import Orient.Rec.Annuli
import Orient.Rec.Charges
import Orient.Design.Walls

/-! The hierarchy for the actual records. Failure centres are active at
every level. A selection of exponent k misses at most k levels. -/
noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec
open Concrete.Code

def active (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) :=
  failures r j p X ∪
    ((selections r j p X).filter fun a => a.2 ≤ r.a.topBit i).image Prod.fst

def late (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) :=
  (selections r j p X).filter fun a => r.a.topBit i < a.2

def step (r : Run) (j i : ℕ) := r.a.R i * r.spacing j / 1024

def W (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (encode r 1 j p X).W (failed p (r.spacing j) (r.a.tol j) X)

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud}

lemma R_pos (hx : r.admissible j p X) (hb : 1 < r.a.B) (i) : 0 < r.a.R i := by
  have a : 0 < ⌈r.a.β^2⌉₊ := by
    by_contra! z
    have e : p.L = 0 := by
      rw [hx.1,Params.M,Params.R,Nat.eq_zero_of_le_zero z]
      simp
    exact p.pos.ne' e
  exact Nat.mul_pos a (pow_pos (by omega : 0 < r.a.B) _)

lemma bigB (w : Window) : ∀ᶠ a in table w, 2097152 ≤ a.B := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 14 < 26) 2097152] with h hh
  refine .of_forall fun _ _ _ => ?_
  change 2097152 ≤ ⌈h 14⌉₊
  exact_mod_cast hh.le.trans (Nat.le_ceil _)

lemma hierarchy (hx : r.admissible j p X) (hb : 2097152 ≤ r.a.B) :
    ∃ N, Hierarchy p (step r j) (active r j p X) N := by
  have b : 1 < r.a.B := by omega
  have pos (i) : 0 < step r j i := by
    have hl := spacing_pos hx
    have hp := R_pos hx b i
    unfold step
    positivity
  choose N h using fun i => net_exists p (active r j p X i) (pos i).le
  refine ⟨N,h,?_,pos,?_⟩
  · intro i k hik
    have le : r.a.topBit i ≤ r.a.topBit k := monotone_nat_of_le_succ (Concrete.top_mono b) hik
    refine Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono _ ?_)
    exact fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      le_trans (Finset.mem_filter.mp h).2 le⟩
  intro i
  have e : step r j (i+1) = r.a.B * step r j i := by
    simp only [step,Params.R,pow_succ,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (pos i).le

lemma top_ge (hx : r.admissible j p X) (hb : 4 ≤ r.a.B) (i : ℕ) : i ≤ r.a.topBit i := by
  have r0 := R_pos hx (by omega) 0
  have h : (4:ℝ)^i ≤ r.a.R i := by
    have lt : 4^i ≤ r.a.R i := by
      simp only [Params.R,pow_zero,mul_one] at r0 ⊢
      exact (Nat.pow_le_pow_left hb i).trans (Nat.le_mul_of_pos_left _ r0)
    exact_mod_cast lt
  rw [show (4:ℝ)^i = ((2:ℝ)^i)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num] at h
  apply Nat.le_log_of_pow_le (by decide)
  apply Nat.le_floor
  push_cast
  calc
    _ = (((2:ℝ)^i)^2)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
    _ ≤ _ := (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le
        ((one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h) (by norm_num))

lemma delay (hx : r.admissible j p X) (hb : 4 ≤ r.a.B) :
    (∑ i ∈ Finset.range (j+1), ((late r j p X i).card:ℝ)) ≤ 2*W r j p X := by
  let S := selections r j p X
  let I := Finset.range (j+1)
  let d := failed p (r.spacing j) (r.a.tol j) X
  have e (i) : ((late r j p X i).card:ℝ) =
      ∑ a ∈ S, if r.a.topBit i < a.2 then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [late,S]
  simp_rw [e]
  rw [Finset.sum_comm]
  change _ ≤ 2*((d:ℝ) + ∑ a ∈ S, (1+Real.log (2^a.2)))
  rw [mul_add,Finset.mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum ?_)
  intro a _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Real.log_pow]
  have h : (I.filter fun i => r.a.topBit i < a.2) ⊆ Finset.range a.2 := by
    intro i hi
    exact Finset.mem_range.mpr ((top_ge hx hb i).trans_lt (Finset.mem_filter.mp hi).2)
  have c := Finset.card_le_card h
  rw [Finset.card_range] at c
  refine (Nat.cast_le.mpr c).trans ?_
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) a.2]

lemma active_le (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) :
    ((active r j p X i).card:ℝ) ≤ W r j p X := by
  unfold active
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine le_trans ?_ (Record.W_lower (encode r 1 j p X) _)
  exact add_le_add (Nat.cast_le.mpr Finset.card_image_le)
    (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))))

lemma active_diff (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) :
    (active r j p X j \ active r j p X i).card ≤ (late r j p X i).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Prod.fst))
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp hx with h|h
  · exact (hn (Finset.mem_union_left _ h)).elim
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  have m := (Finset.mem_filter.mp ha).1
  refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,lt_of_not_ge fun e => hn ?_⟩)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩))

lemma active_nonempty (hx : r.admissible j p X) : (active r j p X j).Nonempty := by
  obtain ⟨x,h,t|t⟩ := hx.2.1
  · obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr t
    have le := (hx.2.2.2.1 x h).2 k hk
    obtain ⟨y,⟨hy,_⟩,_⟩ := bit_choice (p := p) le x h hk
    exact ⟨y,Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst
      (Finset.mem_filter.mpr ⟨hy,le⟩))⟩
  exact ⟨x.1,Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst
    (Finset.mem_filter.mpr ⟨h,t⟩))⟩

theorem hierarchy_gain (hx : r.admissible j p X) (hb : 4 ≤ r.a.B)
    {N : ℕ → Finset Plane} (h : Hierarchy p (step r j) (active r j p X) N) :
    (j:ℝ)+1 ≤ ((j:ℝ)+1)*(N j).card ∧
      ((j:ℝ)+1)*(N j).card ≤ 4*W r j p X + iso p (step r j) N j := by
  obtain ⟨x,m⟩ := active_nonempty hx
  obtain ⟨y,hy,_⟩ := (h.net j).cover _ m
  refine ⟨le_mul_of_one_le_right (by positivity) (by
    exact_mod_cast (Finset.card_pos.mpr ⟨y,hy⟩)),?_⟩
  let I := Finset.range (j+1)
  have g (i : ℕ) (hi : i ∈ I) :
      ((N j).card:ℝ) ≤ (N i).card + ((late r j p X i).card:ℝ) := by
    have e : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rcases e.eq_or_lt with rfl|lt
    · exact le_add_of_nonneg_right (by positivity)
    exact_mod_cast le_trans (final_net h.net
      (show 2*step r j i ≤ step r j j by linarith [h.scales lt,h.pos i]))
      (Nat.add_le_add_left (active_diff r j p X i) _)
  have a := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at a
  have c := Nat.cast_le (α := ℝ) |>.mpr (h.count j)
  unfold I at a
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at a
  push_cast at c
  linarith [active_le r j p X j,delay hx hb,Nat.cast_nonneg (α := ℝ) (N j).card]

end Orient.Rec

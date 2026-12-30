import LJLow.CrRestriction

/-! # Lemma 11.6. Cross terms between distinct squares -/

open MeasureTheory Filter Set Topology
namespace LJ.Low.Index
open LJ LowStatement
variable {N : ℕ} {m n ℓ : ℝ} {x u : Mob N}

private lemma small_far (hn : 2 < n) (hm : n < m) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Plane, r ≤ ‖v‖ → ∀ i j, |HV m n v i j| ≤ ε * dcy ((n+2)/2) v := by
  obtain ⟨A,hA,ha⟩ := HV_bound hn hm one_pos
  let p := (n+2)/2
  have h1 := ((tendsto_rpow_neg_atTop (show 0 < n-p by unfold p; linarith)).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul A
  rw [mul_zero] at h1
  obtain ⟨r,hr⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds he))
  refine ⟨max r 1,lt_max_of_lt_right one_pos,fun v hv i j => ?_⟩
  obtain ⟨h2,h3⟩ := max_le_iff.mp hv
  have h4 : A * dcy (n-p) v ≤ ε := (hr _ h2).le
  refine (ha v h3 i j).trans ?_
  have he' : dcy n v = dcy (n-p) v * dcy p v := by rw [dcy_mul,sub_add_cancel]
  rw [he',← mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 (dcy_pos _ _).le

open Classical in
noncomputable def piece (c : Fin N → Plane) (q : Plane) (u : Mob N) : Mob N :=
  fun i => if q = c i then u i else 0

private lemma two_pieces {Q : Finset Plane} (c : Fin N → Plane) (hc : ∀ i, u i ≠ 0 → c i ∈ Q)
    (i j : Fin N) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let b := fun a : Plane => bf M a a
    (∑ q ∈ Q, b (piece c q u i - piece c q u j)) =
      if c i = c j then b (u i - u j) else b (u i) + b (u j) := by
  classical
  intro b
  have h0 : b 0 = 0 := bf_zero_left _ _
  have h1 : ∀ i, (∑ q ∈ Q, b (piece c q u i)) = b (u i) := by
    intro k
    by_cases hk : u k = 0
    · simp [piece,hk,h0]
    · rw [Finset.sum_eq_single_of_mem (c k) (hc _ hk)]
      · simp [piece]
      · intro q _ hne; simp [piece,hne,h0]
  by_cases h : c i = c j
  · rw [ite_eq_left h]
    by_cases hm : c i ∈ Q
    · rw [Finset.sum_eq_single_of_mem (c i) hm]
      · simp [piece,h]
      · intro q _ hne; simp [piece,← h,hne,h0]
    · have hi : u i = 0 := by_contra fun hh => hm (hc i hh)
      have hj : u j = 0 := by_contra fun hh => hm (h.symm ▸ hc j hh)
      simp [piece,hi,hj,h0]
  · rw [ite_eq_right h,← h1 i,← h1 j,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hq : q = c i
    · subst q; simp [piece,h,h0]
    · simp only [piece,ite_eq_right hq,zero_sub,h0,zero_add]
      exact bf_neg _ _

private lemma far_piece {Q : Finset Plane} {r ε : ℝ} (he : 0 < ε)
    (hf : ∀ v : Plane, r ≤ ‖v‖ → ∀ i j, |HV m n v i j| ≤ ε * dcy ((n+2)/2) v)
    (c : Fin N → Plane) (hc : ∀ i, u i ≠ 0 → c i ∈ Q)
    (hd : ∀ i, u i ≠ 0 → ∀ j, u j ≠ 0 → c i ≠ c j → r ≤ ‖x i - x j‖) (i j : Fin N) :
    let b := fun a : Plane => bf (HV m n (x i - x j)) a a
    let T := Finset.univ.filter fun i => u i ≠ 0
    let f := fun i j => if j ∈ T then dcy ((n+2)/2) (x i - x j) * ‖u i‖ ^ 2 else 0
    b (u i - u j) ≤ (∑ q ∈ Q, b (piece c q u i - piece c q u j)) + 12 * ε * (f i j + f j i) := by
  classical
  intro b T f
  rw [two_pieces c hc i j _]
  have hp : ∀ a b, 0 ≤ f a b := fun a b => by
    unfold f; split
    · exact mul_nonneg (dcy_pos _ _).le (sq_nonneg _)
    · exact le_rfl
  have h1 := mul_nonneg (show 0 ≤ 12 * ε by positivity) (add_nonneg (hp i j) (hp j i))
  split_ifs with h
  · exact le_add_of_nonneg_right h1
  by_cases hi : u i = 0
  · simp only [b,hi,zero_sub,bf_neg,bf_zero_left,zero_add]
    exact le_add_of_nonneg_right h1
  by_cases hj : u j = 0
  · simp only [b,hj,sub_zero,bf_zero_left,add_zero]; exact le_add_of_nonneg_right h1
  have ht := hf _ (hd _ hi _ hj h)
  have hb : ∀ z, |b z| ≤ 4 * (ε * dcy ((n+2)/2) (x i - x j)) * ‖z‖ ^ 2 := bf_le ht
  have hv : ‖u i - u j‖ ^ 2 ≤ 2 * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (u j)) 2,sq_nonneg (‖u i‖ - ‖u j‖)]
  unfold f
  rw [ite_eq_left (show j ∈ T by simp [T,hj]),ite_eq_left (show i ∈ T by simp [T,hi]),dcy_sub_comm _ (x j) (x i)]
  linarith only [(abs_le.mp (hb (u i - u j))).2, (abs_le.mp (hb (u i))).1,
    (abs_le.mp (hb (u j))).1, mul_le_mul_of_nonneg_left hv
      (mul_nonneg he.le (dcy_pos ((n+2)/2) (x i - x j)).le)]

/-- No finiteness condition on the frozen complement is needed, as the
frozen interaction terms split exactly over the pieces. -/
theorem split_squares (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : Finset Site) (N : ℕ) (x u : Mob N) (Q : Finset Plane) (c : Fin N → Plane),
    IsolatedMotion ℓ x u → (∀ i, u i ≠ 0 → c i ∈ Q) →
    (∀ i, u i ≠ 0 → ∀ j, u j ≠ 0 → c i ≠ c j → r ≤ ‖x i - x j‖) →
    frozenPairHess m n ℓ S x u ≤
      (∑ q ∈ Q, frozenPairHess m n ℓ S x (piece c q u)) + ε * sqLength u := by
  classical
  let p := (n+2)/2
  obtain ⟨K,hK,h⟩ := sep_dcy (show 0 < 8/10 * ℓ by positivity) (show 2 < p by unfold p; linarith)
  let e := ε / (12*K)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨r,hr,hf⟩ := small_far hn hm he'
  refine ⟨r,hr,?_⟩
  intro S N x u Q c hu hc hd
  let T := Finset.univ.filter fun i => u i ≠ 0
  let f := fun i j => if j ∈ T then dcy p (x i - x j) * ‖u i‖ ^ 2 else 0
  have h1 : ∑ i, ∑ j, f i j ≤ K * sqLength u := by
    unfold sqLength
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h T x (x i) (fun j hj k _ hjk =>
      hu j (Finset.mem_filter.mp hj).2 k hjk)) (sq_nonneg _)
  let b := fun (w : Mob N) i j =>
    bf (HV m n (x i - x j)) (w i - w j) (w i - w j)
  let a := fun (w : Mob N) i => ∑' z : {z : Site // z ∉ S},
    bf (HV m n (x i - triPoint ℓ z.val)) (w i) (w i)
  have h2 : ∀ i j, b u i j ≤ (∑ q ∈ Q, b (piece c q u) i j) + 12*e*(f i j+f j i) :=
    far_piece he' hf c hc hd
  have h3 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h2 i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h3
  have hswap : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  have h4 : ∑ i, ∑ j, ∑ q ∈ Q, b (piece c q u) i j =
      ∑ q ∈ Q, ∑ i, ∑ j, b (piece c q u) i j := by
    rw [Finset.sum_comm (s := Q)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap,h4] at h3
  have h5 : ∑ i, a u i = ∑ q ∈ Q, ∑ i, a (piece c q u) i := by
    rw [Finset.sum_comm (s := Q)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u i = 0
    · simp [a,piece,hi,bf_zero_left]
    rw [Finset.sum_eq_single_of_mem (c i) (hc _ hi)]
    · simp [a,piece]
    · intro q _ hq; simp [a,piece,hq,bf_zero_left]
  have h6 : 12*e*K = ε := by unfold e; field_simp
  change 1/2 * (∑ i, ∑ j, b u i j) + ∑ i, a u i ≤
    (∑ q ∈ Q, (1/2 * (∑ i, ∑ j, b (piece c q u) i j) + ∑ i, a (piece c q u) i)) + _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,h5]
  linarith only [h3,mul_le_mul_of_nonneg_left h1 he'.le,congrArg (fun y => y * sqLength u) h6]

end LJ.Low.Index

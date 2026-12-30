import Orient.Swap.Margin
import Orient.Swap.Retain
import Orient.Swap.Refill

/-! (6.1) The common, smoothed plane rule of the concrete design. -/
noncomputable section
open LJ LJ.Local Filter Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}

lemma retained_charge (n : Numeric a) (v : a.Valid) (sc : LocalScale a)
    (hi : (run a U).Input j) (hp : a.radius j ≤ p.L) {A C B : Cloud} {z : Plane}
    (hs : separated p a.η (A ∪ C)) (hc : ∀ u ∈ A ∪ C, u.1 ∈ p.domain) (hd : Disjoint A C)
    (hA : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j)
    (sub : B ⊆ up p z C)
    (pos : chance (up p z C) (fun x => cap (3*K₀ a*a.R j) ‖x.1-z‖) B ≠ 0) :
    let r := run a U
    |r.smooth j p (A ∪ C) - r.smooth j p C -
      convolve a (r.U j) (a.R j) z B (up p z A)| ≤
        chargeConst a.w a.η (K₀ a) * a.β / (a.R j:ℝ)^2 := by
  intro r
  let R := (a.R j:ℝ)
  let K := K₀ a
  let rad := 6*K*R
  obtain ⟨hr,hR,hL,long,ml⟩ := period_bounds n sc hp
  have hη : 0 < a.η := v.2.2.1
  have rp : 0 < R := zero_lt_one.trans_le hr
  have hk : 1 ≤ K := K_large a
  have kr : R ≤ K*R := le_mul_of_one_le_left rp.le hk
  have large : 8*rad ≤ p.L := by unfold rad K R; linarith
  have sm : small a.η (a.minL j) (a.budget j) (r.U j) := hi.1 j le_rfl
  have hb : a.budget j ∈ Icc (0:ℝ) 1 := by
    have g := budget_le (a := a) v.2.2.2.2.2.2.2.2.2.2.1 j
    exact ⟨g.1,g.2.trans n.reserve⟩
  obtain ⟨T,hT,eq,inc,out⟩ := retention hk rp sub pos
  have e := Finset.union_sdiff_of_subset hT
  have short (u) (hu : u ∈ up p z A) : ‖u.1-z‖ ≤ 2*K*R := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact hA _ hx
  have near (u) (hu : u ∈ up p z A) : ‖u.1-z‖ ≤ rad-R := by
    unfold rad
    linarith [short u hu]
  have within : ∀ x ∈ B ∪ up p z A, ‖x.1-z‖ ≤ rad := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact inc _ h
    exact (near x h).trans (sub_le_self _ rp.le)
  have lift : up p z (A ∪ T) = B ∪ up p z A := by
    rw [← eq,Finset.union_comm]
    exact Finset.image_union ..
  have inside (x) (hx : x ∈ up p z (A ∪ T)) : x.1 ∈ Metric.closedBall z rad :=
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact within _ (lift ▸ hx))
  have far (x) (hx : x ∈ A) (y) (hy : y ∈ C \ T) : R ≤ sepDist p y.1 x.1 :=
    removed_far hk rp long (hA _ hx) (out _ hy)
  have sep : separated none a.η (B ∪ up p z A) := by
    rw [← lift]
    have s : A ∪ T ⊆ A ∪ C := Finset.union_subset_union (Finset.Subset.refl _) hT
    exact up_sep (X := A ∪ T) (p := p) (fun _ h _ g => hs _ (s h) _ (s g)) z
  have loc := localized sm hb.1 ml (zero_lt_one.trans_le sc.1) large hη hR hL
    (A := A) (C := T) (F := C \ T) (by rw [e]; exact hs)
    (by rw [e]; exact hc) Finset.disjoint_sdiff (by rw [e]; exact hd) inside near far
  dsimp only at loc
  rw [e,lift,eq] at loc
  have r0 : 0 ≤ rad := by unfold rad; linarith
  have conv := convolve_error sm hη hb.1 (Nat.cast_pos.mp rp) r0 sep within
  have count := local_count hη hk hr sep within
  have countA : (A.card:ℝ) ≤ (B ∪ up p z A).card := by
    have a' : (up p z A).card = A.card := Finset.card_image_of_injOn (up_inj
      (fun _ h => hc _ (Finset.mem_union_left _ h)))
    exact Nat.cast_le.mpr (a'.symm.le.trans (Finset.card_le_card Finset.subset_union_right))
  have num := local_price (a := a) hb sc.1 hη hr hR hk
    ⟨Nat.cast_nonneg _,countA.trans count⟩ ⟨Nat.cast_nonneg _,count⟩
  rw [abs_sub_comm] at conv
  exact (abs_sub_le _ _ _).trans ((add_le_add loc conv).trans num)

lemma retained_error (n : Numeric a) (v : a.Valid) (sc : LocalScale a)
    (hi : (run a U).Input j) (hp : a.radius j ≤ p.L) {A C B : Cloud} {z : Plane}
    (hs : separated p a.η (A ∪ C)) (hc : ∀ u ∈ A ∪ C, u.1 ∈ p.domain) (hd : Disjoint A C)
    (hA : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j)
    (sub : B ⊆ up p z C)
    (pos : chance (up p z C) (fun x => cap (3*K₀ a*a.R j) ‖x.1-z‖) B ≠ 0) :
    let r := run a U
    |r.smooth j p (A ∪ C) - r.smooth j p C -
      convolve a (r.U j) (a.R j) z B (up p z A)| ≤ a.margin j :=
  (retained_charge n v sc hi hp hs hc hd hA sub pos).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sc.2.2.2.2
      (zero_le_one.trans sc.1)) (sq_nonneg _))

theorem smooth (n : Numeric a) (v : a.Valid) (sc : LocalScale a)
    (hi : (run a U).Input j) (hp : a.radius j ≤ p.L) (ok : (run a U).ChannelOK j p ν) :
    Smooth (run a U) j p ν := by
  let r := run a U
  intro A hs hd inside old
  have hr := (period_bounds n sc hp).1
  have hR : 0 < a.R j := Nat.cast_pos.mp (zero_lt_one.trans_le hr)
  have poly := polygon_radius (l := r.spacing) (p := p) (ν := ν) hR
    (zero_lt_one.trans_le (K_large a)) old
  have hc : ∀ u ∈ A ∪ ν.2.1, u.1 ∈ p.domain := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact (inside _ h).1
    exact (ok.2.2.1 _ h).1
  have b := sc.1
  have c := n.big
  rw [Finset.union_comm] at hs ⊢
  change |r.smooth j p (A ∪ ν.2.1) - r.smooth j p ν.2.1 -
    localH a r.U j p ν A| ≤ a.margin j
  unfold localH
  exact average_error (fun _ => step_range _) (by unfold Params.margin; positivity)
    fun _ sub pos => retained_error (z := ν.1) n v sc hi hp hs hc hd.symm
      (fun _ h => poly _ (inside _ h)) sub pos

theorem smooth_uniform : Uniform D fun r _ => ∀ j, r.Input j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → Smooth r j p ν := by
  intro w
  filter_upwards [local_scale w] with a sc
  exact fun n v _ U _ j h p hp ν ok => smooth n v sc h hp ok

def SeamEstimates (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
    RefillDiscs r j p ν ∧ (0 < r.Zo j p ν → Cover r j p ν ∧
      ∀ q : Period, r.reference j q → q.angle = r.fitAngle j p ν → Ends r j p q ν)

theorem localization_of_seams
    (h : Charts → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → SeamEstimates r j) : Localization D := by
  apply localization_of_estimates
  intro ch w
  filter_upwards [smooth_uniform w,h ch w] with a sm he
  intro n v c U hu j hi sp gates fe p hp ν ok
  obtain ⟨discs,ends⟩ := he n v c U hu j hi sp gates fe p hp ν ok
  exact ⟨sm n v c U hu j hi p hp ν ok,fill_of_discs discs,ends⟩

end Orient.Swap

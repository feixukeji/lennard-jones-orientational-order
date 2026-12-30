import Orient.Thin.Jets

/-! Uniform bounds on the priority factor. Even though the order is
shared, the cost of differentiating is polynomial in the number of
rejections and independent of the number of retained labels. -/
noncomputable section
open Filter Topology LJ LJ.Local
open scoped Classical ContDiff
namespace Orient.Thin
variable {η : ℝ} {p : Period} {k : ℕ}

def active (η : ℝ) (p : Period) (x : Fin k → Plane) (y : Plane) (A : Finset (Fin k)) :=
  A.filter fun i => d p (x i) y ≤ 2*η

lemma active_card (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧
    ∀ (p : Period) {k : ℕ} {x : Fin k → Plane}, (∀ i j, i ≠ j → η < d p (x i) (x j)) →
    ∀ y A, ((active η p x y A).card : ℝ) ≤ M := by
  obtain ⟨K,hK,_,_,h⟩ := packing_all hη
  refine ⟨K * (1+(3*η)^2)^2,by positivity,fun p {k x} hx y A => ?_⟩
  let B := active η p x y A
  have hex (i) (hi : i ∈ B) : ∃ v, ‖x i - y + p.shift v‖ < 3*η :=
    exists_lt_of_ciInf_lt (f := fun v => ‖x i - y + p.shift v‖)
      (lt_of_le_of_lt (Finset.mem_filter.mp hi).2 (by linarith))
  choose! v hv using hex
  let a := fun i => x i + p.shift (v i)
  have hs : Local.Sep η a B := by
    intro i _ j _ hij
    refine (hx i j hij).le.trans ((d_le p (x i) (x j) (v i - v j)).trans ?_)
    rw [p.shift_sub,show x i-x j+(p.shift (v i)-p.shift (v j)) = a i-a j by unfold a; abel]
  refine h B a hs y (3*η) (by positivity) fun i hi => ?_
  rw [show a i-y = x i-y+p.shift (v i) by unfold a; abel]
  exact (hv i hi).le

lemma keep_local (hη : 0 < η) (p : Period) (x : Fin k → Plane) (A : Finset (Fin k)) (y : Plane) :
    keep η p A y =ᶠ[𝓝 x] keep η p (active η p x y A) y := by
  have h : ∀ᶠ z in 𝓝 x, ∀ i, i ∉ active η p x y A → i ∈ A → 2*η ≤ d p (z i) y := by
    refine eventually_all.mpr fun i => ?_
    by_cases ha : i ∈ A
    · by_cases he : i ∈ active η p x y A
      · simp [he]
      have hl : 2*η < d p (x i) y := lt_of_not_ge fun h => he (Finset.mem_filter.mpr ⟨ha,h⟩)
      have hc : Continuous fun z : Fin k → Plane => ‖x i-z i‖ :=
        (continuous_const.sub (continuous_apply i)).norm
      have h0 : ‖x i-x i‖ < d p (x i) y - 2*η := by simpa using hl
      have h1 : ∀ᶠ z in 𝓝 x, ‖x i-z i‖ < d p (x i) y - 2*η := hc.continuousAt (gt_mem_nhds h0)
      filter_upwards [h1] with z hz _ _
      have h2 := d_bound p (x i) y (z i) y
      rw [sub_sub_sub_cancel_right] at h2
      linarith
    · simp [ha]
  filter_upwards [h] with z hz
  exact (Finset.prod_subset (Finset.filter_subset _ _) fun i hi h' => edge_far hη (hz i h' hi)).symm

set_option maxHeartbeats 600000 in
lemma keep_jet (hη : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Period), 4*η < p.L → ∀ {k : ℕ} {x : Fin k → Plane},
      (∀ i j, i ≠ j → η < d p (x i) (x j)) →
      ∀ A y, Jet r C (keep η p A y) x := by
  obtain ⟨M,hM,hm⟩ := active_card hη
  obtain ⟨B,hB,h⟩ := switch_jet hη r
  refine ⟨B*M,by positivity,fun p hp {k x} hx A y => ⟨keep_smooth hη hp A y,fun j hj => ?_⟩⟩
  let I := active η p x y A
  have h1 : Jet r (B*I.card) (keep η p I y) x := by
    unfold keep
    exact Jet.product I (F := fun i (z : Fin k → Plane) => edge η p (z i) y)
      hB.le (fun i _ => h p hp i y x)
  rw [((keep_local hη p x A y).iteratedFDeriv ℝ j).eq_of_nhds]
  exact (h1.enlarge (by positivity) (mul_le_mul_of_nonneg_left (hm p hx y A) hB.le)).bound j hj

theorem ordered_jet (hη : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Period), 4*η < p.L → ∀ {k : ℕ} {x : Fin k → Plane},
      (∀ i j, i ≠ j → η < d p (x i) (x j)) →
      ∀ (n : ℕ) (A : Finset (Fin k)) (Y : Sites), A.card + Y.card = n →
        Jet r (C*Y.card) (ordered η p n A Y) x := by
  obtain ⟨C,hC,h⟩ := keep_jet hη r
  refine ⟨C,hC,fun p hp {k x} hx n A Y hN => ?_⟩
  induction n generalizing A Y with
  | zero => exact Jet.one (by positivity)
  | succ n ih =>
    let F := fun i => ordered η p n (A.erase i) Y
    let G := fun y z => (1-keep η p A y z) * ordered η p n A (Y.erase y) z
    have hF (i) (hi : i ∈ A) : Jet r (C*Y.card) (F i) x := by
      refine ih _ _ ?_
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨_,hi⟩
      omega
    have hG (y) (hy : y ∈ Y) : Jet r (C*Y.card) (G y) x := by
      have hc : ((Y.erase y).card : ℝ) + 1 = Y.card := by
        exact_mod_cast Finset.card_erase_add_one hy
      have h1 := ih A (Y.erase y) (by
        rw [Finset.card_erase_of_mem hy]
        have := Finset.card_pos.mpr ⟨_,hy⟩
        omega)
      have h2 := (h p hp hx A y).complement (keep_bounds η p A y x).1
      have he : C*Y.card = C + C*(Y.erase y).card := by rw [← hc]; ring
      rw [he]
      exact h2.mul h1 hC.le
    have he : ordered η p (n+1) A Y = fun z =>
        ((∑ i ∈ A, F i z) + ∑ y ∈ Y, G y z) / (n+1 : ℝ) := by
      funext z; rw [ordered]
    rw [he]
    exact Jet.average hF hG (by positivity) (by exact_mod_cast hN)

theorem score_deriv_bound (hη : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Period), 4*η < p.L → ∀ {k : ℕ} {x : Fin k → Plane},
      (∀ i j, i ≠ j → η < d p (x i) (x j)) → ∀ A T,
      ‖iteratedFDeriv ℝ r (fun z => score η p (labelled p z A) T) x‖ ≤
        (C * (sites p T).card)^r := by
  obtain ⟨C,hC,h⟩ := ordered_jet hη r
  refine ⟨C,hC,fun p hp {k x} hx A T => ?_⟩
  have he : (fun z => score η p (labelled p z A) T) =ᶠ[𝓝 x]
      ordered η p (A.card + (sites p T).card) A (sites p T) := by
    filter_upwards [separated_nearby hη hx] with z hz
    rw [score,labelled_sites,Finset.card_image_of_injective _ hz,ordered_eq η p _ _ _ hz]
  rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
  exact (h p hp hx _ _ _ rfl).bound _ le_rfl

end Orient.Thin

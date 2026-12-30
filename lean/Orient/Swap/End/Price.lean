import Orient.Swap.End.Layout

/-! Reserve a third of the margin for each of the two smooth comparisons
and for the agreement of the complete reference with the physical density. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.End

def Prices (a : Params) :=
  3*chargeConst a.w a.η (K₀ a) ≤ a.C ∧
  3*chargeConst a.w a.η (10*K₀ a/a.η)*100/a.η^2 ≤ a.C

lemma prices (w : Window) : ∀ᶠ a in table w, Prices a := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => ?_
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 23 < 26) (3*chargeConst w η K),
    knobs_large (by decide : 23 < 26) (3*chargeConst w η (10*K/η)*100/η^2)] with h u v
  exact .of_forall fun β _ _ => ⟨u.le,v.le⟩

namespace Context
variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}
  (c : Context a U j p q ν)
include c

lemma margin_pos : 0 < a.margin j := by
  have h := c.cold.1
  have h' := c.Rpos
  have b := zero_lt_one.trans_le c.num.big
  unfold Params.margin
  positivity

lemma local_cost (cost : Prices a) (hi : (run a U).Input j)
    (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = false) :
    let r := run a U
    |r.smooth j p (ν.2.1 ∪ e.physical) - r.smooth j p ν.2.1 -
      r.localH j p ν e.physical| ≤ a.margin j/3 := by
  intro r
  obtain ⟨hs,hd,hx,hc⟩ := prescribed he ht
  have poly := polygon_radius (l := r.spacing) (p := p) (ν := ν) c.Rpos
    (zero_lt_one.trans_le (K_large a)) (old_of_Zo c.positive)
  have dom : ∀ u ∈ e.physical ∪ ν.2.1, u.1 ∈ p.domain := by
    intro u hu
    rcases Finset.mem_union.mp hu with h|h
    · exact (hx _ h).1
    exact (hc _ h).1
  rw [Finset.union_comm] at hs ⊢
  change |r.smooth j p (e.physical ∪ ν.2.1) - r.smooth j p ν.2.1 -
    localH a r.U j p ν e.physical| ≤ _
  unfold localH
  refine average_error (fun _ => step_range _) (div_nonneg c.margin_pos.le (by norm_num))
    fun _ sub pos => (retained_charge (z := ν.1) c.num c.valid c.scale hi c.hp hs dom hd.symm
      (fun _ h => poly _ (hx _ h)) sub pos).trans ?_
  rw [Params.margin,div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right cost.1 c.cold.1.le])
    (sq_nonneg _)

lemma split_cost (cost : Prices a) {X : Cloud}
    (sep : separated none a.η X)
    (small : ∀ x ∈ X, ‖x.1-centre (a.R j) p ν‖ ≤ 9*length (run a U) j) :
    X.card * errorPerSite a (a.budget j) (width a j) ≤ a.margin j/3 := by
  let d := width a j
  let K := 10*K₀ a/a.η
  have η := c.η
  have kp := K_large a
  have hk : 1 ≤ K := (le_div_iff₀ η).mpr (by linarith [c.scale.2.1])
  have eq : K*d = K₀ a*a.R j := by unfold K d width; field_simp
  have base := c.hr
  have hd : 1 ≤ d := by
    have u := c.toBandSize.unit
    have s := c.toBandSize.small
    have h := c.gap
    have ηb : 1 ≤ a.η*a.R j/10 := by
      by_contra! bad
      have hp : 0 < K₀ a := zero_lt_one.trans_le kp
      have b : d < 1 := bad
      have f := cost.2
      have constant : 1 ≤ chargeConst a.w a.η K := by
        have cap : 1 ≤ capCount a.η K := one_le_pow₀ (by
          have := zero_lt_one.trans_le hk
          exact le_add_of_nonneg_right (by positivity))
        have pc := pairConst_pos a.w η
        have lip := pairLip_pos a.w η
        have kk := zero_lt_one.trans_le hk
        have nn := zero_le_one.trans cap
        unfold chargeConst
        dsimp only
        exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le cap
          (le_add_of_nonneg_left (by positivity))) (by positivity)
      have le : 300 ≤ a.C*a.η^2 := by
        have f' := (div_le_iff₀ (by positivity : 0 < a.η^2)).mp f
        unfold K at constant
        linarith
      have h' : a.C ≤ (a.R j:ℝ) := (by linarith [c.num.big,c.num.cold] : a.C ≤ a.β).trans
        (radius_ge c.num j)
      linarith [mul_le_mul_of_nonneg_right h' (sq_nonneg a.η),
        mul_le_mul_of_nonneg_right c.scale.2.1 (mul_nonneg η.le (Nat.cast_nonneg (α := ℝ) (a.R j)))]
    exact ηb
  have bound (x) (hx : x ∈ X) : ‖x.1-centre (a.R j) p ν‖ ≤ 6*K*d := by
    rw [mul_assoc,eq]
    refine (small _ hx).trans ?_
    change 9*((run a U).spacing j * a.R j) ≤ _
    have h : 9*(run a U).spacing j ≤ 6*K₀ a := by linarith only [c.upper,c.pos]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (a.R j))]
  have cnt := local_count η hk hd sep bound
  have hb := budget_le (a := a) c.valid.2.2.2.2.2.2.2.2.2.2.1 j
  have est := local_price (a := a) ⟨hb.1,hb.2.trans c.num.reserve⟩ c.scale.1 η hd c.bounds.1 hk
    ⟨Nat.cast_nonneg _,cnt⟩ ⟨le_rfl, by unfold capCount; positivity⟩
  simp only [price,zero_mul,mul_zero,add_zero] at est
  apply est.trans
  rw [show d = a.η*a.R j/10 from rfl,Params.margin]
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < a.η^2)).mp cost.2)
    c.cold.1.le
  have r := c.Rpos
  unfold K
  field_simp
  linarith

end Context
end Orient.Swap.End

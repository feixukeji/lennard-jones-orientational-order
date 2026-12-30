import Order.MeanShell
import Order.RankAllowance
import Orient.Rigid

/-! Sum the physical static correction and its linear stress over all
scales. The finite rank expansion is taken at the last scale allowed by
the period. The omitted reference terms are included in the same sum. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

set_option maxHeartbeats 1700000 in
theorem static_rank {η B : ℝ} (he : 0 < η) (hb : 5 ≤ B) :
    ∃ A > 0, ∀ {r : Run} {j : ℕ} {p : Period} {b : Record} {y : b.Space} {F : Book}
      {γ : ℝ}, r.a.η = η → listRadius r.a = B → r.a.Valid → Numeric r.a →
      r.Input j → r.Spaced j → Margin r.a (r.spacing j) → r.spacing j ≤ 1 →
      8 ≤ p.L → r.a.η < p.L → 1 ≤ b.fixed → b.fixed = b.K.card →
      b.K = univ.image (fun i => p.wrap (b.pin i)) → separated p r.a.η (b.placed p y) →
      TightCoverage r.a.analytic → Root.DeepApproximation r F γ j p b y →
      (∀ i, Good (r.spacing j) r.a.analytic (lifted b p y) (p.wrap (y i))) →
      ∀ f, Occupied b p y (r.spacing j) r.a.analytic f → (∀ i, (f i).tolerance ≤ 1/100) →
      Fans.Labels (b := b) (p := p) (y := y) →
      let l := r.spacing j
      let Y := b.placed p y
      let Z := site r.a (r.U j)
      let S := covered p l r.a.analytic Y b.K
      |r.U j p Y - (b.free*Z l + stress l S b.free Z)| ≤
        A*(deviation p l r.a.analytic Y + b.fixed) := by
  have bp : 0 < B := by linarith
  obtain ⟨C,hc,rig⟩ := Rec.Fibre.Mesh.square_rigidity Orient.rigidity
  obtain ⟨J,hJ,price⟩ := mean_shell he hb hc rig
  obtain ⟨K,hK,der⟩ := Mod.site_derivatives he bp.le
  obtain ⟨_,_,series⟩ := Mod.site_series he bp.le
  have kp := zero_lt_one.trans_le hK
  have rank : 0 ≤ Root.rankAllowance η B := by
    unfold Root.rankAllowance Root.shellCharge
    positivity
  refine ⟨Root.rankAllowance η B + 2*J + 4998*K,by positivity,?_⟩
  intro r j p b y F γ eta rad val num input sp mar hi hp span one count fixed sep tc deep
    good f occ small lab l Y Z S
  subst η B
  let D := deviation p l r.a.analytic Y
  let E := D + b.fixed
  have dn : 0 ≤ D := sum_nonneg fun _ _ => by split <;> positivity
  have dE : D ≤ E := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have nE : 0 ≤ E := dn.trans dE
  have fixedE : (b.fixed:ℝ) ≤ E := le_add_of_nonneg_left dn
  have pin : b.K.Nonempty := card_pos.mp (count ▸ one)
  have Kcost : (b.K.card:ℝ) ≤ E := count ▸ fixedE
  have full : 1 ≤ E := le_trans (by exact_mod_cast one) fixedE
  have gap : 2*r.a.η < l := mar.gap
  have pl : 0 < l := by linarith
  have low : r.a.η < l := by linarith
  have hB : 5 ≤ listRadius r.a*l := (list_scale val sp).2
  have cut : 32 ≤ listDepth (listRadius r.a) l := by unfold listDepth; linarith
  obtain ⟨n,hr,wide⟩ := Root.last_scale p hp
  obtain ⟨v,h₀,h₁,ap⟩ := deep n 16 (listDepth (listRadius r.a) l) (by linarith) hr wide
  have choice : Root.LiftChoice p b y v (2^n) := ⟨h₀,h₁⟩
  have bound := budget_le val.2.2.2.2.2.2.2.2.2.2.1 j
  have nd := bound.1
  have hd := bound.2.trans num.reserve
  have outer := (ap y (Or.inl rfl)).trans
    (Root.rank_allowance he bp pl hi nd hd count fixedE full n)
  have reg := (input.1 j le_rfl).1
  have norm := Root.plane_norm (input.1 j le_rfl)
  obtain ⟨g,tw,energy⟩ := occ.initial_frame lab
  have charge (w) : (g.path w).energy ≤ 4998*E :=
    (energy w).trans (mul_le_mul_of_nonneg_left dE (by norm_num))
  have h := price g tw reg norm nd hd gap hi hB span pin fixed sep tc small good
    v choice hr wide E nE Kcost (occ.cost.trans dE) charge
  have valSum : HasSum (terms r.a (r.U j) l) (Z l) := (terms_sum bp.le norm nd low).1.hasSum
  have derSum := (series rfl reg norm nd l low).1
  have sum := sum_shell_difference (N := b.free) (l := l) (s := radialTotal f g.angle)
    (Root.has_sum_deep (y := y) wide cut pin (r.U j) v) valSum derSum
    (show 0 ≤ J*E by positivity) (fun k => (h k).trans_eq (mul_right_comm _ _ _))
  have bd : |deriv Z l| ≤ K := by
    have e := (der rfl reg norm nd l low).2.2
    change |Z l| + |deriv Z l| + _ ≤ _ at e
    linarith only [e,abs_nonneg (Z l),abs_nonneg (deriv (deriv Z) l),
      mul_le_of_le_one_right kp.le hd]
  have spoke : spokeError f g.angle ≤ 4998*E := by
    have e := charge ⟨0,fun _ => 0,∅,∅,0⟩
    rw [g.path_energy] at e
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans e
  have area := occ.stress g.angle Z
  have coef : |l*deriv Z l/6| ≤ K := by
    rw [abs_div,abs_mul,abs_of_pos pl,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [mul_le_of_le_one_left (abs_nonneg (deriv Z l)) hi,bd,kp]
  have last := area.trans (mul_le_mul coef spoke
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) kp.le)
  have e := (abs_sub_le _ _ _).trans (add_le_add outer sum)
  change |r.U j p Y - (b.free*Z l + l/6*deriv Z l*radialTotal f g.angle)| ≤ _ at e
  have q := (abs_sub_le (r.U j p Y) (b.free*Z l + l/6*deriv Z l*radialTotal f g.angle)
    (b.free*Z l + stress l S b.free Z))
  rw [add_sub_add_left_eq_sub] at q
  rw [show l/6*deriv Z l = l*deriv Z l/6 by ring] at q e
  change |l*deriv Z l/6*radialTotal f g.angle - stress l S b.free Z| ≤ _ at last
  change _ ≤ _ * E
  linarith only [e,last,q]

end Orient.Vib

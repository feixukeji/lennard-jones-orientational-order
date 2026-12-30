import Orient.Vib.Fin.Activation
import Orient.Vib.Fin.Parameter
import Orient.Vib.Fin.Interval
import Orient.Vib.Ideal

/-! Passage from finite smooth ensembles to the three bounds in
`Responses`. The regularization limit is taken at fixed M. -/
noncomputable section
open Filter Set Topology
namespace Orient.Vib.FinVol

def sites (M : ℕ) := (M:ℝ)^2

structure Family (r : Run) (B : ℝ) where
  dim : ℕ → ℕ
  model : ∀ M, Correction → ℕ → ℕ → ℝ → Ensemble (dim M)
  nonneg : 0 ≤ B
  valid : ∀ U, ReferenceInput r U → ∀ k, ∀ᶠ M in atTop,
    (∀ x ∈ interval r.a.w, Tendsto (fun i => pressure (model M U k i) (sites M) x)
      atTop (𝓝 (approx r U k M x))) ∧
    ∀ᶠ i in atTop, Spacing (model M U k i) (interval r.a.w) (sites M) B
  change : ∀ U, ReferenceInput r U → ∀ V, ReferenceInput r V → ∀ δ, 0 ≤ δ →
    PlaneNorm r.a.η (U-V) δ → ∀ k x, x ∈ interval r.a.w → ∀ᶠ M in atTop, ∀ᶠ i in atTop,
      Change (model M U k i x) (model M V k i x) (sites M) B δ
  activation : ∀ U, ReferenceInput r U → ∀ k l, k ≤ l → ∀ x ∈ interval r.a.w,
    ∀ᶠ M in atTop, ∀ᶠ i in atTop, Nonempty (Ensemble.Activation
      (model M U k i x) (model M U l i x) (B*sites M*(step r.a k l)^2))

namespace Family
variable {r : Run} {B : ℝ} (F : Family r B) (tr : MidpointTransport)
    {U V : Correction} {x δ : ℝ}

include F tr in
lemma smooth (hu : ReferenceInput r U) (k : ℕ) :
    ∀ᶠ M in atTop, SmoothOn (approx r U k M) (interval r.a.w) (3*B) ∧
      ∀ x ∈ interval r.a.w, Tendsto
        (fun i => deriv (pressure (F.model M U k i) (sites M)) x)
        atTop (𝓝 (deriv (approx r U k M) x)) := by
  filter_upwards [F.valid U hu k,eventually_gt_atTop 0] with M hv hm
  have n : 0 < sites M := by unfold sites; positivity
  exact limit_smooth (convex_Ioo _ _) isOpen_Ioo (mul_nonneg (by norm_num) F.nonneg)
    (hv.2.mono fun _ h => h.smooth tr isOpen_Ioo n F.nonneg) hv.1

include F tr in
lemma correction (hu : ReferenceInput r U) (hv : ReferenceInput r V)
    (hd : 0 ≤ δ) (norm : PlaneNorm r.a.η (U-V) δ) (k : ℕ) (hx : x ∈ interval r.a.w) :
    ∀ᶠ M in atTop, distance (approx r U k M) (approx r V k M) x ≤ 3*B*δ := by
  filter_upwards [F.valid U hu k,F.valid V hv k,F.smooth tr hu k,F.smooth tr hv k,
    F.change U hu V hv δ hd norm k x hx,eventually_gt_atTop 0] with M a b c d h hm
  apply le_of_tendsto (((a.1 x hx).sub (b.1 x hx)).abs.add ((c.2 x hx).sub (d.2 x hx)).abs)
  filter_upwards [a.2,b.2,h] with i u v e
  exact u.correction tr isOpen_Ioo (by unfold sites; positivity) hx v hd e

include F in
lemma ordered_walls (hu : ReferenceInput r U) {k l : ℕ} (h : k ≤ l)
    (hx : x ∈ interval r.a.w) :
    ∀ᶠ M in atTop, |mass r U k x M - mass r U l x M| ≤ 3*B*(step r.a k l)^2 := by
  filter_upwards [F.valid U hu k,F.valid U hu l,F.activation U hu k l h x hx,
    eventually_gt_atTop 0] with M a b q hm
  have n : 0 < sites M := by unfold sites; positivity
  rw [← add_sub_add_left_eq_sub (mass r U k x M) (mass r U l x M) (r.site U x)]
  apply le_of_tendsto ((a.1 x hx).sub (b.1 x hx)).abs
  filter_upwards [q] with i hi
  obtain ⟨p⟩ := hi
  change |pressure _ _ x-pressure _ _ x| ≤ _
  rw [pressure,pressure,← sub_div,abs_div,abs_of_pos n,div_le_iff₀ n]
  have e := mul_nonneg (mul_nonneg F.nonneg n.le) (sq_nonneg (step r.a k l))
  exact p.bound.trans (by linarith)

include F tr in
theorem responses (dom : Domain r.a) (budget : 15*B ≤ r.a.Fbudget) :
    Responses r (interval r.a.w) (3*B) := by
  refine ⟨convex_Ioo _ _,isOpen_Ioo,dom.extend,dom.shift,
    mul_nonneg (by norm_num) F.nonneg,by linarith,
    fun _ hu k => (F.smooth tr hu k).mono fun _ h => h.1,
    fun _ hu _ hv _ hd h k _ hx => F.correction tr hu hv hd h k hx,?_⟩
  intro U hu k l x hx
  rcases le_total k l with e|e
  · exact F.ordered_walls hu e hx
  filter_upwards [F.ordered_walls hu e hx] with M hm
  rw [abs_sub_comm,step,min_comm]
  exact hm

end Family
end Orient.Vib.FinVol

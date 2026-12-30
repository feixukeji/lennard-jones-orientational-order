import Orient.Vib.Fin.Transfer
import Orient.Vib.Branch

/-! The finite-volume spacing derivative and its sensitivity to changes of
the correction. `N` is the number of sites; include the constant term
`-N * site` in the energy when applying the estimates. -/
noncomputable section
open Filter Set Topology
namespace Orient.Vib.FinVol

variable {d : ℕ} {J : Set ℝ} {N B x y δ : ℝ} {a b : ℝ → Ensemble d}

def pressure (a : ℝ → Ensemble d) (N x : ℝ) := (a x).value / N

structure Spacing (a : ℝ → Ensemble d) (J : Set ℝ) (N B : ℝ) : Prop where
  size : ∀ x ∈ J, |(a x).value| + |(a x).slope| ≤ B*N
  remainder : ∀ x ∈ J, ∀ y ∈ J, (a x).Remainder (a y) (y-x) (B*N*(y-x)^2)
  variation : ∀ x ∈ J, ∀ y ∈ J, (a x).Transfer (a y) |x-y| (B*N)

def Change (a b : Ensemble d) (N B δ : ℝ) :=
  a.Remainder b 0 (B*N*δ) ∧ b.Remainder a 0 (B*N*δ) ∧ a.Transfer b δ (B*N)

private lemma differentiable {f : ℝ → ℝ} {u : ℝ} (op : IsOpen J) (hx : x ∈ J)
    (h : ∀ y ∈ J, |f y - f x - (y-x)*u| ≤ B*(y-x)^2) :
    HasDerivAt f u x := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_dist_tendsto_zero]
  have t : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have m := (t.const_add x).eventually (op.eventually_mem (by simpa using hx : x+0 ∈ J))
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun s : ℝ => B*|s|) (𝓝[≠] 0) (𝓝 0) by simpa using t.abs.const_mul B)
  filter_upwards [m,self_mem_nhdsWithin] with s hs he
  have ne : s ≠ 0 := he
  have w := h (x+s) hs
  rw [add_sub_cancel_left] at w
  rw [Real.dist_eq,smul_eq_mul,← div_eq_inv_mul,
    show (f (x+s)-f x)/s-u = (f (x+s)-f x-s*u)/s by field_simp,
    abs_div,div_le_iff₀ (abs_pos.mpr ne),mul_assoc,← sq,sq_abs]
  exact w

namespace Spacing
variable (tr : MidpointTransport) (h : Spacing a J N B)
include tr h

lemma slope_lip (hx : x ∈ J) (hy : y ∈ J) :
    |(a x).slope - (a y).slope| ≤ 2*(B*N)*|x-y| :=
  (a x).transfer (a y) tr (abs_nonneg _) (h.variation x hx y hy)

lemma derivative (op : IsOpen J) (hx : x ∈ J) :
    HasDerivAt (pressure a N) ((a x).slope/N) x := by
  apply HasDerivAt.div_const
  apply differentiable (f := fun z => (a z).value) (B := 3*(B*N)) op hx
  intro y hy
  have f := (a x).lower (a y) (h.remainder x hx y hy)
  have g := (a y).lower (a x) (h.remainder y hy x hx)
  have w := mul_le_mul_of_nonneg_left (h.slope_lip tr hy hx) (abs_nonneg (y-x))
  rw [← abs_mul,mul_left_comm,← sq,sq_abs] at w
  have p : 0 ≤ 2*(B*N)*(y-x)^2 := (abs_nonneg _).trans w
  rw [abs_le]
  constructor <;> linarith only [f,g,p,(abs_le.mp w).2]

theorem smooth (op : IsOpen J) (n : 0 < N) (b : 0 ≤ B) :
    SmoothOn (pressure a N) J (3*B) := by
  refine ⟨fun _ hx => (h.derivative tr op hx).differentiableAt,?_,?_⟩
  · intro x hx
    rw [(h.derivative tr op hx).deriv,pressure,abs_div,abs_div,abs_of_pos n,← add_div,
      div_le_iff₀ n]
    linarith [h.size x hx,mul_nonneg b n.le]
  intro x hx y hy
  rw [(h.derivative tr op hx).deriv,(h.derivative tr op hy).deriv,← sub_div,abs_div,
    abs_of_pos n,div_le_iff₀ n]
  linarith [h.slope_lip tr hx hy,show 0 ≤ B*N*|x-y| by positivity]

theorem correction (op : IsOpen J) (n : 0 < N) (hx : x ∈ J)
    (g : Spacing b J N B) (hd : 0 ≤ δ) (e : Change (a x) (b x) N B δ) :
    distance (pressure a N) (pressure b N) x ≤ 3*B*δ := by
  have v : |(a x).value - (b x).value| ≤ B*N*δ := by
    rw [abs_le]
    constructor <;> linarith [(a x).lower (b x) e.1,(b x).lower (a x) e.2.1]
  have s := (a x).transfer (b x) tr hd e.2.2
  rw [distance,(h.derivative tr op hx).deriv,(g.derivative tr op hx).deriv,pressure,
    pressure,← sub_div,← sub_div,abs_div,abs_div,abs_of_pos n,← add_div,div_le_iff₀ n]
  linarith

end Spacing
end Orient.Vib.FinVol

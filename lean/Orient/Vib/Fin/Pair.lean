import Orient.Vib.Fin.Log
import Orient.Vib.Fin.Resolution
import Orient.Vib.Fin.Regularize

/-! From a common Euclidean chart and a variance decomposition on each
regularization to `TracePair` in the original singular-wall variables. -/
noncomputable section
open Filter Finset Orient.Vib.Cpl
namespace Orient.Vib.FinVol

variable {L M : ℕ} {v : Field L → ℝ} {w : Field M → ℝ} {C B t : ℝ}

/-- A partition into orthogonal bands of normalized block averages
on the smaller torus and the matching patch of the larger one.
Translation invariance allows the trace to be evaluated on this patch. -/
def ChartsAt (v : Field L → ℝ) (w : Field M → ℝ) (t C : ℝ) :=
  let m := Real.sqrt (2*t)
  ∃ d e k : ℕ, ∃ (U : Law d k) (V : Law e k) (S : Box k),
    CommonBox U V S C M m ∧ ∃ R : Resolution U V S C M m,
      trace v t = ∑ j ∈ range R.levels, (R.band j).avg U ∧
      trace w t = ∑ j ∈ range R.levels, (R.band j).avg V

lemma ChartsAt.individual (bl : BrascampLieb) (h : ChartsAt v v t C)
    (hl : 0 < L) (ht : startMass L ≤ t) (ht' : t ≤ 1) :
    trace v t ≤ 4*C*(1-Real.log t) := by
  obtain ⟨_,_,_,u,_,_,c,R,hv,_⟩ := h
  rw [hv]
  exact individual_trace u bl hl ht ht' c.pos.le _ R.size R.left

lemma ChartsAt.difference (bl : BrascampLieb) (cn : CommonNoise) (h : ChartsAt v w t C)
    (hm : 0 < M) (ht : startMass M ≤ t) :
    |trace v t-trace w t| ≤ 2*traceCost C*(t/startMass M)^(-(5/4:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,c,R,hv,hw⟩ := h
  rw [hv,hw]
  refine (resolved_trace bl cn c R).trans_eq ?_
  let y := Cpl.factor M (Real.sqrt (2*t))
  have p : 0 ≤ y := zero_le_one.trans (factor_ge _ _)
  have a : t/startMass M = y^4 := (mass_scale hm ht).symm
  rw [a,Real.rpow_neg (by positivity),← Real.rpow_natCast_mul p,
    show ((4:ℕ):ℝ)*(5/4) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

structure Models (v : Field L → ℝ) (w : Field M → ℝ) (C : ℝ) where
  left : Approximation v
  right : Approximation w
  low : ∀ᶠ i in atTop, ∀ t ∈ Set.Icc (startMass L) (startMass M),
    ChartsAt (left.fn i) (left.fn i) t C
  high : ∀ᶠ i in atTop, ∀ t, startMass M ≤ t → ChartsAt (left.fn i) (right.fn i) t C

theorem tracePair (bl : BrascampLieb) (cn : CommonNoise) (hm : 0 < M) (hl : M ≤ L)
    (hv : Weight v) (hw : Weight w) (h : Models v w C)
    (low : 4*C ≤ B) (high : 2*traceCost C ≤ B) : TracePair v w B := by
  have m : (1:ℝ) ≤ M := by exact_mod_cast hm
  have a : startMass M ≤ 1 :=
    (div_le_one (by positivity : 0 < 2*(M:ℝ)^2)).mpr (by nlinarith)
  have l := hm.trans_le hl
  apply tracePair_limit hm l hv hw h.left h.right
  filter_upwards [h.low,h.high] with i f g
  constructor
  · intro t ht
    have p : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht.1
    have q := ht.2.trans a
    exact ((f t ht).individual bl l ht.1 q).trans (mul_le_mul_of_nonneg_right low
      (by linarith [Real.log_nonpos p.le q]))
  intro t ht
  have p : 0 < startMass M := by unfold startMass; positivity
  exact ((g t ht).difference bl cn hm ht).trans (mul_le_mul_of_nonneg_right high
    (Real.rpow_nonneg (div_nonneg (p.le.trans ht) p.le) _))

end Orient.Vib.FinVol

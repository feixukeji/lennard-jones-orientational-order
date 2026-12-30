import Orient.Evo.Dyn.Stage

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

abbrev Fn := Cloud → ℝ≥0∞
def Bounded (r : Run) (j : ℕ) (p : Period) (f : Fn) (b : ℝ≥0∞) :=
  ∀ X, r.sectorOK j p X → f X ≤ b

structure Nice (r : Run) (j : ℕ) (p : Period) (f : Fn) : Prop where
  meas : Borel f
  bound : ∃ b, b ≠ ⊤ ∧ Bounded r j p f b

variable {r : Run} {p : Period} {j : ℕ} {f g : Fn} {b : ℝ≥0∞}

lemma Borel.mul (m : Borel f) (n : Borel g) : Borel (fun X => f X * g X) :=
  fun _ _ _ h => (m _ h).mul (n _ h)

lemma Nice.one (r : Run) (j : ℕ) (p : Period) : Nice r j p 1 :=
  ⟨fun _ _ _ _ => measurable_const,1,by simp,fun _ _ => le_rfl⟩

lemma Nice.mul (m : Nice r j p f) (n : Nice r j p g) : Nice r j p (fun X => f X * g X) := by
  obtain ⟨a,d,h⟩ := m.bound
  obtain ⟨b,e,u⟩ := n.bound
  exact ⟨m.meas.mul n.meas,a*b,ENNReal.mul_ne_top d e,
    fun X t => mul_le_mul (h _ t) (u _ t) bot_le bot_le⟩

lemma Nice.finite (m : Nice r j p f) {X : Cloud} (hx : r.sectorOK j p X) : f X ≠ ⊤ := by
  obtain ⟨_,d,h⟩ := m.bound
  exact ne_top_of_le_ne_top d (h _ hx)

lemma cur_ne_top (r : Run) (j : ℕ) (p : Period) (t : ℝ) (X : Cloud) :
    current r j p t X ≠ ⊤ := by
  unfold current
  split <;> simp

lemma nice_finite (m : Nice r j p f) (X : Cloud) (t : ℝ) :
    current r j p t X * f X ≠ ⊤ := by
  by_cases ok : r.sectorOK j p X
  · exact ENNReal.mul_ne_top (cur_ne_top _ _ _ _ _) (m.finite ok)
  simp [current,ok]

def observable (r : Run) (j : ℕ) (p : Period) (f : Fn) (t : ℝ) (x : Sample (r.a.topBit j+1)) :=
  (current r j p t (draw x) * f (draw x)).toReal

def arriving (r : Run) (j : ℕ) (p : Period) (t : ℝ) (X : Cloud) :=
  ENNReal.ofReal (masked r j p (inflow r j p t) X)
def leaving (r : Run) (j : ℕ) (p : Period) (X : Cloud) := ENNReal.ofReal (r.exitRate j p X)

namespace Stage
variable (h : Stage r j p)
include h

lemma arrive_nice {t : ℝ} (ht : t ∈ unitTime) : Nice r j p (arriving r j p t) :=
  ⟨fun _ _ _ m => (h.rate_meas t ht _ m).ennreal_ofReal,_,ENNReal.ofReal_ne_top,
    fun X ok => ENNReal.ofReal_le_ofReal (by rw [masked,ite_eq_left ok]; exact h.rate t ht X ok)⟩

lemma leave_nice : Nice r j p (leaving r j p) :=
  ⟨fun _ _ _ m => (h.out _ m).ennreal_ofReal,_,ENNReal.ofReal_ne_top,
    fun X _ => ENNReal.ofReal_le_ofReal (h.exit X).2⟩

lemma zero_mass : instant r j p 1 0 = r.Z j p := by rw [instant_zero h.s.η h.prop,eval_one]

lemma cur_le {t : ℝ} (ht : t ∈ unitTime) (X : Cloud) :
    current r j p t X ≤ ENNReal.ofReal (Real.exp (jumpBound r j p)) * current r j p 0 X := by
  by_cases ok : r.sectorOK j p X
  · have a : r.flow j t p X - r.U j p X ≤ jumpBound r j p :=
      ((h.prop.2.2.2.2 t ht).2.1 p (h.s.minL (j+1) le_rfl) _ ok).1.2
    simp only [current,ok,↓reduceIte,h.prop.1,neg_zero,zero_mul,zero_add,sub_self,
      Real.exp_zero,mul_one]
    rw [ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by linarith [mul_nonneg ht.1 (h.exit X).1]))) bot_le
  simp [current,ok]

lemma instant_bound (bf : Bounded r j p f b) (fin : b ≠ ⊤) {t : ℝ} (ht : t ∈ unitTime) :
    instant r j p f t ≤ b * (ENNReal.ofReal (Real.exp (jumpBound r j p)) * r.Z j p) := by
  rw [← h.zero_mass,instant_one,← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top,
    ← integrate_const_mul _ _ _ _ fin]
  apply integrate_mono
  intro X _
  by_cases ok : r.sectorOK j p X
  · rw [mul_comm]
    exact mul_le_mul (bf _ ok) (h.cur_le ht _) bot_le bot_le
  simp [current,ok]

lemma finite (m : Nice r j p f) {t : ℝ} (ht : t ∈ unitTime) : instant r j p f t ≠ ⊤ := by
  obtain ⟨b,d,e⟩ := m.bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top d (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.z))
    (h.instant_bound e d ht)

lemma obs_integral (m : Nice r j p f) {t : ℝ} (ht : t ∈ unitTime) :
    Integrable (observable r j p f t) (refMeasure _ p.domain) ∧
    (∫ x, observable r j p f t x ∂refMeasure _ p.domain) = (instant r j p f t).toReal := by
  have a := (h.current_meas t ht).mul m.meas
  have q := reference_apply a (r.a.topBit j+1) p.domain
  have l := a _ (draw_many (k := r.a.topBit j+1))
  exact ⟨real_integrable l (q ▸ h.finite m ht) (fun _ => nice_finite m _ _),
    (integral_toReal l.aemeasurable (.of_forall fun _ => lt_top_iff_ne_top.mpr (nice_finite m _ _))).trans
      (congrArg ENNReal.toReal q)⟩

end Stage
end Orient.Evo.Dyn

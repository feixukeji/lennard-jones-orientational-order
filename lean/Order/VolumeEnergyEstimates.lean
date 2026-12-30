import Order.VolumeEnergySides
import Order.VolumeEnergyGas

/-! Compare both endpoints of the exponent. For a far operation keep
the source value of the flow comparison with its original sign. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Concrete Thin Flow.Exponent

variable {r : Run} {j k : ℕ} {d : Disc} {u : Plane} {t B M : ℝ} {V : Correction}
  {x : Args k} {σ : Fin k → Bits} {J I : Finset (Fin k)} {A : Cloud} {o : Op k}

private lemma values (s : Scale r j d.p) (h : Tuple r j d x σ)
    (a : alignedChange r j d u x σ I J A) (m : u ∈ common r.a j d)
    (nn : 0 ≤ M) (ctl : control r j d V M) :
    |change d V x σ I J A []| ≤
      2 * Flow.packing r.a * (r.a.R j:ℝ)^2 * (M * (16 * weight d u)) := by
  have wn := nn_weight d u
  refine changed (l := []) s h a (by simp [Compatible]) (by simp) (by positivity) ?_
  intro n y τ hy i near l len _ _
  have e := List.length_eq_zero_iff.mp (show l.length = 0 from len)
  subst l
  have ok : admissible r j d y τ (i,none) := ⟨hy.ball,hy.sep,hy.col,Or.inl rfl⟩
  exact (ctl _ _ _ _ ok).trans (mul_le_mul_of_nonneg_left (near_weight m near) nn)

private lemma first (h : admissible r j d x σ o)
    (a : alignedChange r j d u x σ I J A)
    (nn : 0 ≤ M) (ctl : control r j d V M) :
    |change d V x σ I J A [o]| ≤ 2*M*weight d (x o.1) := by
  have a' := first_cmp h (valid a) nn ctl
  have b' := first_cmp h ((tuple h).empty I) nn ctl
  exact (abs_sub _ _).trans ((add_le_add a' b').trans_eq (by ring))

private lemma total (s : Scale r j d.p) (bn : 0 ≤ B) :
    r.B₀ j + B ≤ r.B₀ j * (1+B) := by
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (le_mul_of_one_le_left bn s.base)

lemma value_est (s : Scale r j d.p) (gasData : GasData r j d)
    (bn : 0 ≤ B) (ctl : control r j d (r.flow j t) B)
    (h : Tuple r j d x σ) (m : u ∈ common r.a j d)
    (a : alignedChange r j d u x σ I J A) :
    |change d (gas r) x σ I J A [] + change d (r.flow j t) x σ I J A []| ≤
      Flow.factor r.a * r.B₀ j * (r.a.R j:ℝ)^2 * (1+B) * weight d u := by
  have vn := zero_le_one.trans s.base
  have f := Flow.factor_one r.a
  have pn := Flow.packing_nn r.a
  have wn := nn_weight d u
  refine (abs_add_le _ _).trans ((add_le_add (values s h a m vn gasData.first)
    (values s h a m bn ctl)).trans ?_)
  calc
    _ = 32 * Flow.packing r.a * (r.B₀ j+B) * (r.a.R j:ℝ)^2 * weight d u := by ring
    _ ≤ Flow.factor r.a * (r.B₀ j*(1+B)) * (r.a.R j:ℝ)^2 * weight d u := by
      have hp := (factor_min r.a).2.1
      have hv := total s bn
      gcongr
    _ = _ := by ring

lemma op_est (s : Scale r j d.p) (gasData : GasData r j d)
    (bn : 0 ≤ B) (ctl : control r j d (r.flow j t) B)
    (h : admissible r j d x σ o) (a : alignedChange r j d u x σ I J A) :
    |change d (gas r) x σ I J A [o] + change d (r.flow j t) x σ I J A [o]| ≤
      Flow.factor r.a * r.B₀ j * (1+B) * weight d (x o.1) := by
  have vn := zero_le_one.trans s.base
  refine (abs_add_le _ _).trans ((add_le_add (first h a vn gasData.first)
    (first h a bn ctl)).trans ?_)
  rw [← add_mul,← mul_add,mul_assoc (Flow.factor r.a)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [(factor_min r.a).1] : 2 ≤ Flow.factor r.a)
      (total s bn) (by positivity) (zero_le_one.trans (Flow.factor_one _))) (nn_weight _ _)

private lemma gas_steps (gd : GasData r j d) (u : Plane) :
    Steps r j d u (gas r) 1 (r.B₀ j / (1+d.R)^6) := by
  intro n y τ hy i _ l len comp fresh
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  exact gd.pair _ y τ a ⟨hy.ball,hy.sep,hy.col,comp a (by simp)⟩ i (fresh a (by simp))

private lemma far_gas (s : Scale r j d.p) (gd : GasData r j d)
    (h : admissible r j d x σ o) (a : alignedChange r j d u x σ I J A)
    (far : nearRadius r.a j < ‖x o.1-u‖) :
    |change d (gas r) x σ I J A [o]| ≤
      Flow.factor r.a * r.B₀ j * (r.a.R j:ℝ)^2 / (1+d.R)^6 := by
  have vn := s.base
  have rad := d.nonneg
  have comp : Compatible d.e [o] := by
    intro a ha; rw [List.mem_singleton.mp ha]; exact h.2.2.2
  have ne : ∀ i ∈ I \ J, ∀ a ∈ [o], a.1 ≠ i := by
    intro i hi v hv
    rw [List.mem_singleton.mp hv]
    intro eq
    rw [eq] at far
    unfold nearRadius at far
    linarith only [s.kr,a.2.1 i hi,far]
  refine (changed s (tuple h) a comp ne (by positivity : 0 ≤ r.B₀ j / (1+d.R)^6)
    (gas_steps gd u)).trans ?_
  rw [← mul_div_assoc,mul_right_comm (2*Flow.packing r.a)]
  have cost : 2 * Flow.packing r.a ≤ Flow.factor r.a :=
    by linarith only [Flow.packing_nn r.a,(factor_min r.a).2.1]
  gcongr

lemma jump_est (s : Scale r j d.p) (gd : GasData r j d) (bn : 0 ≤ B)
    (ctl : control r j d (r.flow j t) B) (h : admissible r j d x σ o)
    (a : alignedChange r j d u x σ Finset.univ J A)
    (far : nearRadius r.a j < ‖x o.1-u‖) {sign : ℝ} (hs : |sign| = 1) :
    sign * (change d (gas r) x σ Finset.univ J A [o] +
      change d (r.flow j t) x σ Finset.univ J A [o]) ≤
    jumpGap r j d t B sign x σ o + Flow.factor r.a * r.B₀ j * (r.a.R j:ℝ)^2 / (1+d.R)^6 := by
  have pair := far_gas s gd h a far
  have post := first_cmp h (valid a) bn ctl
  have sign_le (v : ℝ) : sign*v ≤ |v| := (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])
  have g := (sign_le _).trans pair
  have v := (sign_le _).trans post
  unfold change at g ⊢
  rw [cmp_sector d (r.flow j t),jumpGap]
  linarith only [g,v]

end Orient.Evo.Volume.Energy

import Orient.External

/-! Backward iteration with one adjustable Young parameter. The last
twelve contractions are kept in the estimate; this makes the endpoint
bound independent of the mass even when m is arbitrarily large. -/
noncomputable section
namespace Orient.Vib.Cpl

def decay (r y : ℝ) := 1/y^12 + 1/(r*Real.sqrt r*y^4)

lemma floor_decay {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    1/y^12 ≤ decay r y := le_add_of_nonneg_right (by positivity)

lemma decay_pos {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : 0 < decay r y :=
  lt_of_lt_of_le (by positivity) (floor_decay hr hy)

def growth : ℝ := 4^13

def threshold (C : ℝ) := 2*growth*C

def uniform (C : ℝ) := C + 2*C*((threshold C)^12+1)

variable {C y r : ℝ} {B : ℕ → ℝ}

def Step (C r y : ℝ) (j : ℕ) (b b' : ℝ) :=
  ∀ t : ℝ, 0 < t → b ≤ C*4^j/(t*y)*b' +
    C*(4^j*t^12/y^12 + 64^j*decay r y)

private lemma contract (hc : 0 < C) (hr : 0 < r) (hy : 0 < y)
    {j : ℕ} {b b' : ℝ} (h : Step C r y j b b') :
    b ≤ b'/(2*growth*y) + C*(threshold C ^ 12 + 1)*growth^j * decay r y := by
  have g : 0 < growth := by unfold growth; positivity
  have p : 0 < threshold C := by unfold threshold; positivity
  refine (h (threshold C * 4^j) (by positivity)).trans ?_
  apply add_le_add
  · exact le_of_eq (by unfold threshold; field_simp)
  have a : (4:ℝ)^j*(threshold C * 4^j)^12/y^12 =
      threshold C ^ 12 * growth^j * (1/y^12) := by
    unfold growth
    rw [mul_pow,← pow_mul,← pow_mul]
    ring
  have w : (64:ℝ)^j ≤ growth^j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num [growth]) _
  rw [a]
  have z := mul_le_mul_of_nonneg_left (floor_decay hr hy)
    (by positivity : 0 ≤ threshold C ^ 12 * growth^j)
  have u := mul_le_mul_of_nonneg_right w (decay_pos hr hy).le
  exact (mul_le_mul_of_nonneg_left (add_le_add z u) hc.le).trans_eq (by ring)

theorem iterate (hc : 0 < C) (hr : 0 < r) (hy : 1 ≤ y)
    {N : ℕ} (many : 12 ≤ N) (size : r^2 ≤ growth^N)
    (h : ∀ j < N, Step C r y j (B j) (B (j+1)))
    (last : B N ≤ C*r^2) : B 0 ≤ uniform C * decay r y := by
  have p : 0 < y := by linarith
  have g : 0 < growth := by unfold growth; positivity
  have f : 0 < decay r y := decay_pos hr p
  let L := 2*C*(threshold C ^ 12+1)
  have lp : 0 < L := by unfold L; positivity
  have e (j : ℕ) (hj : j ≤ N) :
      B j ≤ growth^j * (L * decay r y + C/y^(N-j)) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,pow_zero,div_one]
      exact last.trans ((mul_comm _ _).le.trans (mul_le_mul size
        (le_add_of_nonneg_left (by positivity)) hc.le (by positivity)))
    | of_succ j hj ih =>
      have q := contract hc hr p (h j hj)
      refine q.trans ((add_le_add (div_le_div_of_nonneg_right ih
        (by positivity : 0 ≤ 2*growth*y)) le_rfl).trans ?_)
      have ne : N-j = N-(j+1)+1 := by omega
      rw [pow_succ,ne,pow_succ]
      have i : L*decay r y ≤ y*(L*decay r y) := le_mul_of_one_le_left (by positivity) hy
      have k := mul_le_mul_of_nonneg_left (add_le_add i
        (show C/y^(N-(j+1)) ≤ 2*(C/y^(N-(j+1))) by
          linarith [show 0 < C/y^(N-(j+1)) by positivity])) (by positivity : 0 ≤ growth^j*growth)
      refine (add_le_add (div_le_div_of_nonneg_right k
        (by positivity : 0 ≤ 2*growth*y)) le_rfl).trans_eq ?_
      unfold L
      field_simp
      ring
  have t := e 0 (Nat.zero_le N)
  rw [pow_zero,one_mul,Nat.sub_zero] at t
  have l := (one_div_le_one_div_of_le (by positivity : 0 < y^12)
    (pow_le_pow_right₀ hy many)).trans (floor_decay hr p)
  exact t.trans ((add_le_add le_rfl
    (show C/y^N ≤ C*decay r y by rw [div_eq_mul_one_div]; gcongr)).trans_eq (by
      unfold L uniform; ring))

end Orient.Vib.Cpl

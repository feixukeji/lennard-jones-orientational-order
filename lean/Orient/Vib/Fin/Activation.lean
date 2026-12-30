import Orient.Vib.Fin.Transfer

/-! Activating a family of walls. The constant in the quadratic Taylor
bound may diverge with the volume and the wall regularization. Only the
expected first derivative has to be uniform. -/
noncomputable section
open Filter Set Topology Orient.Vib.Cpl
namespace Orient.Vib.FinVol
namespace Ensemble
variable {d : ℕ} {a b : Ensemble d} {B : ℝ}

structure Activation (a b : Ensemble d) (B : ℝ) where
  path : ℝ → Ensemble d
  start : path 0 = a
  stop : path 1 = b
  increase : ∀ u, a.K u ≤ b.K u
  A : ℝ
  taylor : ∀ s ∈ Icc (0:ℝ) 1, ∃ f g, Budget (path s).P f B ∧ Budget (path s).P g A ∧
    ∀ t ∈ Icc s 1, ∀ u, (path t).K u - (path s).K u ≤ (t-s)*f u + (t-s)^2*g u

lemma Activation.increment (h : Activation a b B) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc s 1) :
    (h.path s).value - (h.path t).value ≤ (t-s)*B + (t-s)^2*h.A := by
  obtain ⟨f,g,hf,hg,e⟩ := h.taylor s hs
  have w : (h.path s).Remainder (h.path t) 0 ((t-s)*B+(t-s)^2*h.A) :=
    ⟨_,(hf.mul (sub_nonneg.mpr ht.1)).add (hg.mul (sq_nonneg _)),
      fun u => by simpa using e t ht u⟩
  linarith [(h.path s).lower (h.path t) w]

lemma Activation.subdivide (h : Activation a b B) {n : ℕ} (hn : 0 < n) :
    a.value - b.value ≤ B + h.A/(n:ℝ) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  let F := fun i : ℕ => (h.path ((i:ℝ)/n)).value
  have q (i : ℕ) (hi : i ∈ Finset.range n) :
      F i - F (i+1) ≤ (1/(n:ℝ))*B + (1/(n:ℝ))^2*h.A := by
    have v : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    have e := h.increment (s := (i:ℝ)/n) (t := ((i:ℝ)+1)/n)
      ⟨by positivity,(div_le_one p).mpr (by linarith)⟩
      ⟨div_le_div_of_nonneg_right (by linarith) p.le,(div_le_one p).mpr v⟩
    rw [← sub_div,add_sub_cancel_left] at e
    simpa only [F,Nat.cast_add,Nat.cast_one] using e
  have g := Finset.sum_le_sum q
  rw [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at g
  simp only [F,Nat.cast_zero,zero_div,div_self p.ne',h.start,h.stop] at g
  exact g.trans_eq (by field_simp)

theorem Activation.bound (h : Activation a b B) : |a.value-b.value| ≤ B := by
  have l : b.value-a.value ≤ 0 := by
    refine (b.compare a).trans (MeasureTheory.integral_nonpos ?_)
    exact fun u => sub_nonpos.mpr (h.increase u)
  rw [abs_of_nonneg (by linarith : 0 ≤ a.value-b.value)]
  have t := (tendsto_const_nhds (x := h.A)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have v := t.const_add B
  rw [add_zero] at v
  exact ge_of_tendsto v ((eventually_gt_atTop 0).mono fun _ hn => h.subdivide hn)

end Ensemble
end Orient.Vib.FinVol

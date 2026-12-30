import LJ.Certificate

/-!
# The exact interpolant of a potential in the class `Pot`

For a solution `(x₁, x₂)` of the interpolation system the pair `mkPair 1 (data1 x₁) (data2 x₂)`
touches `W` to first order at every node, its transform vanishes to first order there, and the
two Poisson identities give its values at the origin in terms of lattice sums of `W`.  With a
`Certificate` the inequalities `f ≤ W` and `g ≥ 0` follow, with equality only at nodes.
-/

open MeasureTheory Set
open scoped Real

namespace LJ

open OAI.SharpPlanar (h Node X K S hexNat)

variable [Pot]

/-- First order contact at the nodes, and the values at the origin. -/
structure Contact (P : RadialPair) : Prop where
  f_node : ∀ n : Node, P.f n.val = W n.val
  f'_node : ∀ n : Node, P.f' n.val = W' n.val
  g_node : ∀ n : Node, P.g n.val = 0
  g'_node : ∀ n : Node, P.g' n.val = 0
  g_zero : P.g 0 = -∑' p : NZ, (hexNat p.1 : ℝ) * W' (hexNat p.1)
  f_zero : P.f 0 = P.g 0 - ∑' p : NZ, W (hexNat p.1)

lemma W_sub_pair (x1 x2 : X) (s : ℝ) :
    W s - (mkPair 1 (data1 x1) (data2 x2)).f s =
      Real.exp (-(π * h) * s) * (T1 s - Hf (data1 x1) (data2 x2) s) := by
  have he : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
    rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
  change W s - (1 * VL s + Real.exp (-(π * h) * s) * Hf (data1 x1) (data2 x2) s) = _
  rw [mul_sub]
  unfold T1 VS
  rw [← mul_assoc, he]
  ring

lemma pair_g (x1 x2 : X) (y : ℝ) :
    (mkPair 1 (data1 x1) (data2 x2)).g y =
      Real.exp (-(π * h) * y) * (Hf (data2 x2) (data1 x1) y - T2 y) := by
  have he : Real.exp (-(π * h) * y) * Real.exp (π * h * y) = 1 := by
    rw [← Real.exp_add, show -(π * h) * y + π * h * y = 0 by ring, Real.exp_zero]
  change 1 * VLhat y + Real.exp (-(π * h) * y) * Hf (data2 x2) (data1 x1) y = _
  rw [mul_sub]
  unfold T2
  rw [mul_neg, ← mul_assoc, he]
  ring

/-- The values at the origin from the two Poisson identities. -/
theorem contact_of_nodes (P : RadialPair) (cf : ∀ n : Node, P.f n.val = W n.val)
    (cf' : ∀ n : Node, P.f' n.val = W' n.val) (cg : ∀ n : Node, P.g n.val = 0)
    (cg' : ∀ n : Node, P.g' n.val = 0) : Contact P := by
  classical
  have hsplit : ∀ (F : ℤ × ℤ → ℝ), Summable F → ∑' p, F p = F 0 + ∑' p : NZ, F p.1 := by
    intro F hF
    have := hF.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
    rw [Finset.sum_singleton] at this
    rw [← this]
    congr 1
    exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : NZ => F p.1)
  have h00 : hexNat (0 : ℤ × ℤ) = 0 := by decide
  have hval := P.poisson_value
  have hder := P.poisson_deriv
  rw [hsplit _ P.summable_f_hex, hsplit _ P.summable_g_hex] at hval
  rw [hsplit _ P.summable_mf', hsplit _ P.summable_g_hex, hsplit _ P.summable_mg'] at hder
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at hval hder
  have s1 : ∀ p : NZ, P.f (hexNat p.1) = W (hexNat p.1) := fun p =>
    cf (OAI.SharpPlanar.hexNode p.1 p.2)
  have s2 : ∀ p : NZ, P.g (hexNat p.1) = 0 := fun p => cg (OAI.SharpPlanar.hexNode p.1 p.2)
  have s3 : ∀ p : NZ, P.f' (hexNat p.1) = W' (hexNat p.1) := fun p =>
    cf' (OAI.SharpPlanar.hexNode p.1 p.2)
  have s4 : ∀ p : NZ, P.g' (hexNat p.1) = 0 := fun p => cg' (OAI.SharpPlanar.hexNode p.1 p.2)
  simp only [s1, s2, s3, s4, mul_zero, tsum_zero, add_zero] at hval hder
  exact ⟨cf, cf', cg, cg', by linarith, by linarith⟩

theorem contact_of_sys {x1 x2 : X} (hx : sys (x1, x2) = rhs) :
    Contact (mkPair 1 (data1 x1) (data2 x2)) := by
  unfold sys rhs at hx
  have eq1 : ∀ ni, (data1 x1).x ni - S (data2 x2).x ni =
      jet (fun s => T1 s - K (extras (data2 x2)) 0 s)
        (fun s => T1' s - K (extras (data2 x2)) 1 s) ni := fun ni =>
    congrArg (fun z : X × X => (z.1 : Node × Bool → ℝ) ni) hx
  have eq2 : ∀ ni, (data2 x2).x ni - S (data1 x1).x ni =
      jet (fun s => T2 s - K (extras (data1 x1)) 0 s)
        (fun s => T2' s - K (extras (data1 x1)) 1 s) ni := fun ni =>
    congrArg (fun z : X × X => (z.2 : Node × Bool → ℝ) ni) hx
  have I1 := interpolation_of_eq (data1 x1) (data2 x2) T1 T1' eq1
  have I2 := interpolation_of_eq (data2 x2) (data1 x1) T2 T2' eq2
  have hfW := W_sub_pair x1 x2
  have hg := pair_g x1 x2
  have he : ∀ s : ℝ, Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := fun s => by
    rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
  set P := mkPair 1 (data1 x1) (data2 x2) with hP
  have cf : ∀ n : Node, P.f n.val = W n.val := fun n => by
    have := hfW n.val
    rw [(I1 n).1, sub_self, mul_zero] at this
    linarith
  have cf' : ∀ n : Node, P.f' n.val = W' n.val := fun n => by
    change 1 * VL' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) * Hf (data1 x1) (data2 x2) n.val
        + Real.exp (-(π * h) * n.val) * Hf' (data1 x1) (data2 x2) n.val) = W' n.val
    rw [(I1 n).1, (I1 n).2]
    unfold T1 T1' VS
    linear_combination (W' (n.val : ℝ) - VL' (n.val : ℝ)) * he n.val
  have cg : ∀ n : Node, P.g n.val = 0 := fun n => by
    rw [hg, (I2 n).1, sub_self, mul_zero]
  have cg' : ∀ n : Node, P.g' n.val = 0 := fun n => by
    change 1 * VLhat' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) *
        Hf (data2 x2) (data1 x1) n.val + Real.exp (-(π * h) * n.val) *
        Hf' (data2 x2) (data1 x1) n.val) = 0
    rw [(I2 n).1, (I2 n).2]
    unfold T2 T2'
    linear_combination (-(VLhat' (n.val : ℝ))) * he n.val
  exact contact_of_nodes P cf cf' cg cg'

/-- The sign conditions of the certificate for the pair. -/
structure Signs (P : RadialPair) : Prop where
  le_W : ∀ s, 0 < s → P.f s ≤ W s
  eq_W : ∀ s, 0 < s → P.f s = W s → ∃ n : Node, s = (n.val : ℝ)
  g_nonneg : ∀ y, 0 < y → 0 ≤ P.g y
  g_zero : ∀ y, 0 < y → P.g y = 0 → ∃ n : Node, y = (n.val : ℝ)

theorem signs_of_certificate (cert : Certificate) {x1 x2 : X} (hx : sys (x1, x2) = rhs) :
    Signs (mkPair 1 (data1 x1) (data2 x2)) := by
  have hc := contact_of_sys hx
  have hf : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) →
      (mkPair 1 (data1 x1) (data2 x2)).f s < W s := by
    intro s hs hn
    have h2 := mul_pos (Real.exp_pos (-(π * h) * s))
      (sub_pos.mpr (cert.sign_direct x1 x2 hx s hs hn))
    rw [← W_sub_pair x1 x2 s] at h2
    linarith
  have hg : ∀ y, 0 < y → (∀ n : Node, y ≠ (n.val : ℝ)) →
      0 < (mkPair 1 (data1 x1) (data2 x2)).g y := by
    intro y hy hn
    rw [pair_g]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (cert.sign_dual x1 x2 hx y hy hn))
  refine ⟨fun s hs => ?_, fun s hs heq => ?_, fun y hy => ?_, fun y hy heq => ?_⟩
  · by_cases hn : ∃ n : Node, s = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn
      exact (hc.f_node n).le
    · exact (hf s hs (not_exists.mp hn)).le
  · by_contra hn
    exact absurd heq (hf s hs (not_exists.mp hn)).ne
  · by_cases hn : ∃ n : Node, y = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn
      exact (hc.g_node n).ge
    · exact (hg y hy (not_exists.mp hn)).le
  · by_contra hn
    exact absurd heq (hg y hy (not_exists.mp hn)).ne'

end LJ

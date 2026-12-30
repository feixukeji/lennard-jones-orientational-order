import Order.TestMotion
import Order.DirectFit
import Order.ShiftRing
import Order.FailedFit
import Order.VertexStar
import Order.ReadBudget

noncomputable section
open LJ LJ.Local Filter Finset Real MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete

lemma strip_positive (w : Window) : ∀ᶠ a in table w, Numeric a →
    ∀ i k, k ∈ Icc 1 (12*Nat.clog 2 (a.R i)) → 0 < mesh a (a.R i) k := by
  filter_upwards [Swap.Str.strip_uniform w] with a h
  intro num i k hk
  obtain ⟨k0,k1⟩ := mem_Icc.mp hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (h num i n k1 true).1

lemma radius_large {a : Params} (hr : LargeR a) (i : ℕ) : 64 ≤ a.R i := by
  exact_mod_cast (show (64:ℝ) ≤ a.R i by linarith only [(hr i).2])

lemma recenter_fit {r : Run} {i j : ℕ} {p : Period} {c : Plane} {P : Patch}
    {X : Cloud} {b : Record} {x : b.Space} {θ K : ℝ} {A : Finset Lattice}
    (R : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (hij : i < j) (hz : 0 < r.a.cz) (le : r.a.cz ≤ r.spacing j)
    (hc : c ∈ p.domain) (hk : 0 < K) (cost : 130*K ≤ r.a.C₁)
    (e1 : K*r.a.lam ≤ discRadius r.a i/2)
    (e2 : 4*(K*r.a.lam)/(r.a.R i:ℝ) ≤ r.spacing i/100)
    (small : r.a.C₁*r.a.lam*(r.a.R i:ℝ)^(1/8:ℝ) ≤ r.spacing i*r.a.R i/10000)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (r.a.R i)), 0 < mesh r.a (r.a.R i) k)
    (patch : ringPatch r j p X i c P)
    (inj : Set.InjOn P ↑(extend (Concrete.patch (r.a.R i) true)))
    (ha : A.Nonempty) (loc : ‖fittedOrigin p b P A θ (r.spacing i) x-c‖ ≤ discRadius r.a i/2)
    (test : readings r.a i (residual p b P A θ (r.spacing i) x) (K*r.a.lam)) :
    ¬failedFit r j p X (i,c) b x := by
  rintro ⟨z,_,near,fail⟩
  obtain ⟨w,ew⟩ := Fibre.lift_period p z c
  let P' := fun v => P v+p.shift w
  have inj' : Set.InjOn P' ↑(extend (Concrete.patch (r.a.R i) true)) :=
    fun _ hv _ hu eq => inj hv hu (add_right_cancel eq)
  obtain ⟨origin,offset⟩ := residual_shift (p := p) (P := P) (θ := θ) (l := r.spacing i) ha x w
  have pos : ‖fittedOrigin p b P' A θ (r.spacing i) x-liftAt p z c‖ ≤ discRadius r.a i/2 := by
    unfold P'
    rwa [origin,ew,add_sub_add_right_eq_sub]
  apply fail P' (shift_ring patch w) inj'
  refine direct_fit (θ := θ) R hr hx hij hz le hc near hk cost e1 e2 small meshPos pos ?_
  rw [← offset] at test
  exact readings_agree (radius_large hr i) meshPos test fun _ hv => cut_agree _ hv

lemma test_threshold {a : Params} {n h : ℕ} {C E : ℝ}
    (hc : 0 < C) (cold : a.Cold) (res : Reserve a) (hh : 0 < h) (hn : h ≤ n)
    (bound : let s := relativeSize n h
      (readCost n h + 5*a.c₂*a.β) * (1+log s)^2 ≤
        a.β*a.geometryBound⁻¹/4 * (a.lam^2*s^(1/4:ℝ)/C))
    (test : a.β*a.geometryBound⁻¹/4 * E < readCost n h + 5*a.c₂*a.β) :
    C * (1+log (relativeSize n h))^2 * E < a.lam^2*(relativeSize n h)^(1/4:ℝ) := by
  let s := relativeSize n h
  have one : 1 ≤ s := (one_le_div (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mpr (Nat.cast_le.mpr hn)
  have f := (mul_lt_mul_of_pos_right test (pow_pos
    (add_pos_of_pos_of_nonneg one_pos (log_nonneg one)) 2)).trans_le bound
  rw [mul_assoc] at f
  have pos := zero_lt_one.trans_le res.geom
  have hβ := cold.1
  have cap := (lt_div_iff₀' hc).mp ((mul_lt_mul_iff_right₀ (by positivity :
    0 < a.β*a.geometryBound⁻¹/4)).mp f)
  exact lt_of_eq_of_lt (by unfold s; ring) cap

end Orient.Rec

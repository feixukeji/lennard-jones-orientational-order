import Order.FitUniform
import Order.ReadingCover
import Order.ReadingWeight

/-! Direct testing of every rectangular average in the selection rule.
The address cost allows two powers of the logarithm in the squared
displacement estimate. A failed coordinate retains its sign at the mean. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete

lemma reading_weight {a : Params} {i : ℕ} (hr : 64 ≤ a.R i)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k) :
    ∑ d, exp (-priceRead a i d) ≤ 1 := by
  have bound := test_weights (show 1 ≤ a.R i by omega) meshPos
  rw [← sum_attach,attach_eq_univ] at bound
  exact signed_weight (fun m : ↥(windows a i) => readCost (a.R i) m.val.2)
    bound (priceRead a i) rfl (fun _ => rfl)

lemma reading_gap {K l s E f : ℝ} (hk : 0 < K) (hl : 0 < l) (hs : 1 ≤ s) (he : 0 ≤ E)
    (large : 4*K*l*s^(1/8:ℝ)/2 ≤ f)
    (small : 1*(1+log s)^2*E < l^2*s^(1/4:ℝ)) :
    K*(l+(1+log s)*√E) < f := by
  have scale := Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/8)
  have e : (1+log s)*√E < l*s^(1/8:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt he,← Real.rpow_mul_natCast (zero_le_one.trans hs)]
    norm_num at small ⊢
    exact small
  linarith only [large,mul_lt_mul_of_pos_left e hk,
    mul_le_mul_of_nonneg_left scale (mul_pos hk hl).le]

theorem window_failure (K : ℝ) (hk : 0 < K) : Uniform D fun r B =>
    ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
      ∃ u ∈ allRings r j p X N, ¬vacant r j p X u ∧
      let γ := precision r.a
      let b := B.encode γ j p X
      (∃ Q, OnPiece B r γ j p b Q ∧
        bandError r j p (b.placed p (∫ z, z ∂Q)) u < 20*r.a.geometryBound*r.a.c₂) ∧
      ∀ P, ringPatch r j p X u.1 u.2 P → anchor r.a u.1 u.2 P →
        Set.InjOn P ↑(extend (patch (r.a.R u.1) true)) →
      ∀ A : Finset Lattice, A.Nonempty → ∀ θ,
        ∃ m ∈ windows r.a u.1, ∃ Q, OnPiece B r γ j p b Q ∧
          let y := ∫ z, z ∂Q
          let E := bandError r j p (b.placed p y) u
          K*(r.a.lam + (1+log (relativeSize (r.a.R u.1) m.2))*√E) <
            ‖mean m.1 (residual p b P A θ (r.spacing u.1) y)‖ := by
  intro w
  filter_upwards [failed_fit w,fit_uniform (4*K) (by positivity) w,large_R w,strip_positive w,
    read_budget w 1 one_pos,reserve w,exit_tuning w] with a fail pass large strip budget res tune
  intro num v cold U hu j inp bad
  let r := D.run a U
  let B := D.book a U
  obtain ⟨p,X,hx,N,net,u,hmem,dense,low,obs⟩ := fail num v cold U hu j inp bad
  refine ⟨p,X,hx,N,net,u,hmem,dense,low,?_⟩
  intro P ring loc inj A ha θ
  let b := B.encode (precision a) j p X
  have hl : 0 < a.lam := v.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr := radius_large large u.1
  have mp := strip num u.1
  let S := readSet a u.1 p b P A θ (r.spacing u.1) (4*K*a.lam)
  obtain ⟨d,Q,onP,supp,cap,miss⟩ := obs _ S read_meas
    (fun x _ => read_cover hr (by positivity) mp x) (priceRead a u.1) (reading_weight hr mp)
  cases d with
  | none =>
    obtain ⟨x,mx,mem,no⟩ := miss (show 2 ≤ 3*a.c₂*a.β by linarith only [tune.2.2.2])
    exact (pass num v cold U hu j inp p X hx N net u hmem P ring loc inj A ha θ x mem mx no).elim
  | some d =>
    refine ⟨d.1.val,d.1.property,Q,onP,?_⟩
    have : IsProbabilityMeasure Q := onP.1
    obtain ⟨hp,hn,_⟩ := window_range hr mp d.1.property
    have estimate := test_threshold one_pos cold res hp hn (budget _ _ hp hn) cap
    have mean := read_average (p := p) (P := P) (A := A) (θ := θ) (l := r.spacing u.1)
      (e := 4*K*a.lam) d Q onP.2.1 supp
    exact reading_gap hk hl ((one_le_div (Nat.cast_pos.mpr hp)).mpr (Nat.cast_le.mpr hn))
      (band_nn ..) mean estimate

end Orient.Rec

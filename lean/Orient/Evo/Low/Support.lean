import Orient.Evo.Low.Placement

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {j : ℕ} {p : Period} {η : ℝ}

lemma wrap_dist (p : Period) {x y : Plane} {d : ℝ}
    (h : ∀ v, d ≤ ‖x-y+p.shift v‖) : d ≤ sepDist p (p.wrap x) (p.wrap y) := by
  obtain ⟨i,hi⟩ := (p.wrap_spec x).2
  obtain ⟨k,hk⟩ := (p.wrap_spec y).2
  apply le_ciInf
  intro v
  have t := h (v-(i-k))
  rw [p.shift_sub,p.shift_sub,hi,hk,add_sub_add_comm,add_add_sub_cancel] at t
  exact t

lemma placed {ι : Type} [Fintype ι] (y : ι → Plane) (hη : 0 < η)
    (d : ∀ i k, i ≠ k → 2*η ≤ sepDist p (p.wrap (y i)) (p.wrap (y k))) :
    separated p η (physical p y) ∧ hardFactor η p (physical p y) = 1 ∧
    (physical p y).card = Fintype.card ι := by
  have h (x) (hx : x ∈ physical p y) (z) (hz : z ∈ physical p y) (ne : x ≠ z) :
      2*η ≤ sepDist p x.1 z.1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    exact d i k (fun e => ne (by rw [e]))
  refine ⟨fun x hx z hz n => lt_of_lt_of_le (by linarith) (h x hx z hz n),?_,?_⟩
  · rw [hardFactor,Finset.prod_eq_one (fun x hx => ?_),Real.sqrt_one]
    apply Finset.prod_eq_one
    intro z hz
    obtain ⟨n,hz⟩ := Finset.mem_erase.mp hz
    exact step_one ((one_le_div hη).mpr (by linarith [h x hx z hz n.symm]))
  rw [physical,Finset.card_image_of_injective,Finset.card_univ]
  intro i k e
  by_contra n
  have a := (d i k n).trans (p.sep_le _ _ 0)
  rw [Prod.mk.inj e |>.1,sub_self,p.shift_zero,zero_add,norm_zero] at a
  linarith

def Small (a : Params) :=
  96 ≤ Real.sqrt a.β ∧ 10000*a.b ≤ a.η ∧
  ∀ t ∈ Icc a.tlo a.thi, 16*a.η ≤ LJ.Exp.ell a.w.m a.w.n t

lemma small_event (w : Window) : ∀ᶠ a in table w, Small a := by
  obtain ⟨C,hC⟩ := interval w
  let K := max C 1
  have hk : 0 < K := lt_max_of_lt_right zero_lt_one
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(16*K)))] with η hη h
  change 0 < η at hη
  change η < 1/(16*K) at h
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 9 < 26) (10000/η)] with u hu
  filter_upwards [eventually_ge_atTop ((96:ℝ)^2)] with β hb
  intro t _
  refine ⟨Real.le_sqrt_of_sq_le hb,?_,?_⟩
  · change 10000*(u 9)⁻¹ ≤ η
    have p : 0 < u 9 := lt_trans (by positivity) hu
    rw [← div_eq_mul_inv,div_le_iff₀ p]
    linarith [(div_lt_iff₀ hη).mp hu]
  intro t ht
  change 16*η ≤ LJ.Exp.ell w.m w.n t
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith [(lt_div_iff₀ (by positivity : 0 < 16*K)).mp h,(hC K (le_max_left _ _)).pos t ht]

theorem supports (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (s : r.Spaced j)
    (f : FreeEnergy r j) (ref : r.reference j p)
    (en : r.complete j (r.spacing j) (r.a.M j) =
      convexEnergy r.a (r.zeroBit j) (r.a.topBit j) (r.spacing j) (r.a.M j))
    (weight : ∀ u : Field (r.a.M j), r.complete j (r.spacing j) (r.a.M j) u ≠ ⊤ →
      ∀ x : Plane, let X := physical p (placeField r j p u x)
                   separated p r.a.η X → hardFactor r.a.η p X = 1 →
                   X.card = (r.a.M j)^2 → Real.exp (crystalLog r j u - 1) ≤ r.W j p X) :
    CrystalEvent r j p := by
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  have L : 1 ≤ p.L := by
    rw [ref]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)).trans
      (c.2.2.2.2.2.2.2.2.2 j _ (s.1 _ le_rfl).1)
  have hr : 0 < r.a.R j := Nat.pos_of_ne_zero fun e => by
    rw [ref,Params.M,e] at L
    norm_num at L
  let _ : NeZero (r.a.M j) := ⟨by unfold Params.M; positivity⟩
  have tr (u : Field (r.a.M j)) (x : Plane) :
      r.complete j (r.spacing j) (r.a.M j) (minus u x) =
      r.complete j (r.spacing j) (r.a.M j) u := by rw [en,energy_const]
  refine ⟨nearPin (r.a.R j) (r.a.M j),0,predIdx,pred_reach,crystal_half hr f tr,?_⟩
  intro u pin hu
  have g := edges b c.1 (en ▸ hu : convexEnergy r.a (r.zeroBit j) (r.a.topBit j)
    (r.spacing j) (r.a.M j) u ≠ ⊤)
  let B := 810 * (r.a.b * Real.sqrt r.a.β)
  have Bn : 0 ≤ B := by unfold B; positivity
  have Bsm : B ≤ Real.sqrt r.a.β * (r.a.η/3) := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right sm.2.1 (Real.sqrt_nonneg r.a.β),
      mul_nonneg b.le (Real.sqrt_nonneg r.a.β)]
  refine ⟨fun i => (short_pin g Bn (pin_nonempty _ hr) pin i).trans_le ?_,
    fun i => (g.pred Bn i).trans Bsm,?_⟩
  · have w := mul_le_mul_of_nonneg_right Bsm (Nat.cast_nonneg (α := ℝ) (r.a.M j))
    have d := mul_le_mul_of_nonneg_right l
      (show 0 ≤ Real.sqrt r.a.β * r.a.M j by positivity)
    have e := mul_le_mul sm.1 L zero_le_one (Real.sqrt_nonneg _)
    rw [ref] at e ⊢
    change 2*(r.a.M j:ℝ)*B+8 ≤ _
    linarith [show 0 ≤ Real.sqrt r.a.β * r.a.M j * r.a.η by positivity]
  intro x _
  obtain ⟨sep,hard,card⟩ := placed (p := p) (placeField r j p u x) η fun i k n =>
    wrap_dist p (delta_lower ref c.1 η (by linarith) g Bn Bsm x n)
  exact ⟨sep,weight _ hu _ sep hard (by simpa [Index,pow_two] using card)⟩

end Orient.Evo.Low

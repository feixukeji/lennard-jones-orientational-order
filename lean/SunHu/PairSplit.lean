import SunHu.Ratios

/-! Reindexing ordered pairs without a spurious boundary factor of two. -/
open LJ LJ.Local MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace SunHu.Cutoff

variable (X : Config) (W : Window)

theorem sum_inside {f : Plane → ℝ}
    (h : Summable (fun i : X.1 => f i.val)) :
    (∑' i : X.1, f i.val) =
      (∑ x ∈ W.points X, f x) + (∑' i : (X.out W.carrier).1, f i.val) := by
  let u : (X.out W.carrier).1 → X.1 := fun i => ⟨i.val,i.2.1⟩
  have inj : Function.Injective u := fun _ _ a =>
    Subtype.ext (congrArg (fun i : X.1 => i.val) a)
  have k : Summable (fun i : (X.out W.carrier).1 => f i.val) := h.comp_injective inj
  have d : Disjoint (W.points X : Set Plane) (X.out W.carrier).1 := by
    rw [W.coe_points]
    exact Set.disjoint_left.mpr fun _ a b => b.2 a.2
  have v : (W.points X : Set Plane) ∪ (X.out W.carrier).1 = X.1 := by
    rw [W.coe_points]
    exact Set.inter_union_sdiff _ _
  have e := HasSum.add_disjoint d ((W.points X).hasSum f) k.hasSum
  rw [v] at e
  exact e.tsum_eq

theorem supported {f : Plane → ℝ} (h : ∀ z, z ∉ W.carrier → f z = 0) :
    HasSum (fun i : X.1 => f i.val) (∑ z ∈ W.points X, f z) := by
  have d : Disjoint (W.points X : Set Plane) (X.out W.carrier).1 := by
    rw [W.coe_points]
    exact Set.disjoint_left.mpr fun _ a b => b.2 a.2
  have v : (W.points X : Set Plane) ∪ (X.out W.carrier).1 = X.1 := by
    rw [W.coe_points]
    exact Set.inter_union_sdiff _ _
  have k : HasSum (f ∘ (Subtype.val : (X.out W.carrier).1 → Plane)) 0 := by
    rw [show f ∘ (Subtype.val : (X.out W.carrier).1 → Plane) = fun _ => 0 from
      funext (fun i => h _ i.2.2)]
    exact hasSum_zero
  have e := HasSum.add_disjoint d ((W.points X).hasSum f) k
  rw [v,add_zero] at e
  exact e

theorem ordered {f : Plane → Plane → ℝ} (sym : ∀ a b, f a b = f b a)
    (out : ∀ x, x ∉ W.carrier → ∀ y, y ∉ W.carrier → f x y = 0)
    (h : Summable (fun t : X.1 × X.1 => f t.1.val t.2.val)) :
    ∑' t : X.1 × X.1, f t.1.val t.2.val =
      (∑ x ∈ W.points X, ∑ y ∈ W.points X, f x y) +
        2*∑ x ∈ W.points X, ∑' y : (X.out W.carrier).1, f x y.val := by
  let Y := X.out W.carrier
  let b := fun x : Plane => ∑' y : X.1, f x y.val
  have k (x) (hx : x ∈ W.points X) : Summable fun y : X.1 => f x y.val :=
    h.prod_factor ⟨_,((Window.mem_points _ _ _).mp hx).1⟩
  have e (x) (hx : x ∈ W.points X) : Summable fun y : Y.1 => f x y.val :=
    (k x hx).comp_injective (i:=fun y : Y.1 => (⟨y.val,y.2.1⟩ : X.1))
      (fun _ _ a => Subtype.ext (congrArg (fun i : X.1 => i.val) a))
  have a (y : Y.1) : b y.val = ∑ x ∈ W.points X, f x y.val := by
    rw [show b y.val = ∑ x ∈ W.points X, f y.val x from
      (supported X W (out _ y.2.2)).tsum_eq]
    exact sum_congr rfl (fun x _ => sym y.val x)
  have c (x) (hx : x ∈ W.points X) :
      b x = (∑ y ∈ W.points X, f x y) + ∑' y : Y.1, f x y.val :=
    sum_inside X W (k x hx)
  rw [h.tsum_prod]
  change (∑' i : X.1, b i.val) = _
  rw [sum_inside X W (f:=b) h.prod,sum_congr rfl c,sum_add_distrib]
  have y : (∑' i : Y.1, b i.val) = ∑ x ∈ W.points X, ∑' i : Y.1, f x i.val := by
    rw [tsum_congr a,←Summable.tsum_finsetSum e]
  rw [y,two_mul,add_assoc]




open LJ.Low Real
def Decays (p : Powers) (S : Config) :=
  Summable (fun y : S.1 => dcy p.n y.val)

variable {p : Powers}

theorem Decays.out (h : Decays p X) : Decays p (X.out W.carrier) :=
  Summable.comp_injective (f:=fun y : X.1 => dcy p.n y.val) h
    (i:=fun y : (X.out W.carrier).1 => (⟨y.val,y.2.1⟩ : X.1))
    (fun _ _ e => Subtype.ext (congrArg (fun i : X.1 => i.val) e))

theorem Decays.power (h : Decays p X) (z : Plane) {s : ℝ} (hs : p.n ≤ s) :
    Summable (fun y : X.1 => ‖z-y.val‖^(-s)) := by
  apply Summable.of_norm_bounded_eventually (Summable.mul_left ((2:ℝ)^p.n) h)
  have far : ∀ᶠ y : X.1 in cofinite, 2*‖z‖+2 ≤ ‖y.val‖ := by
    apply eventually_cofinite.mpr
    refine ((X.2 (2*‖z‖+2)).preimage
      (f:=fun y : X.1 => y.val) Subtype.val_injective.injOn).subset (fun y a => ?_)
    exact ⟨y.2,mem_closedBall_zero_iff.mpr (le_of_not_ge a)⟩
  filter_upwards [far] with y e
  have a := norm_le_norm_sub_add y.val z
  rw [norm_sub_rev] at a
  have b : 1 ≤ ‖z-y.val‖ := by linarith [norm_nonneg z]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (rpow_le_rpow_of_exponent_le b (neg_le_neg hs)).trans
  have q := rpow_le_rpow_of_nonpos (by positivity : 0 < (1+‖y.val‖)/2)
    (by linarith : (1+‖y.val‖)/2 ≤ ‖z-y.val‖) (neg_nonpos.mpr p.n_pos.le)
  rw [Real.div_rpow (by positivity) (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm] at q
  exact q

theorem Decays.vsum (h : Decays p X) (z : Plane) :
    Summable (fun y : X.1 => p.potential ‖z-y.val‖) :=
  (((Decays.power X h z p.hm.le).mul_left p.n).sub
    ((Decays.power X h z le_rfl).mul_left p.m)).div_const _

theorem Intensity_decay {P : Measure Config} {β : ℝ} (h : Intensity P p β) :
    ∀ᵐ X ∂P, Decays p X := by
  obtain ⟨_,_,t⟩ := h
  have b : Integrable (dcy p.n) :=
    integrable_one_add_norm (by simpa [Plane] using p.n_gt)
  obtain ⟨_,_,_,_,a,_,_⟩ := t _ (fun _ => 0) (GB.measurable_dcy p.n) measurable_const
    (fun x => (dcy_pos _ x).le) (fun _ => le_rfl) rfl b (by simp)
  exact a.mono fun _ k => k.1.summable

end SunHu.Cutoff


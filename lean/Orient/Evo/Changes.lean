import Orient.Evo.Winding
import Orient.Design.Timing

/-! A uniform packing bound for both ends of an actual replacement. -/
noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Evo
open Concrete

private lemma cap_radius {b x : ℝ} (hb : 0 < b) (hx : cap b x ≠ 0) : x < 2*b := by
  by_contra! h
  have l := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0 ≤ 2*b-b by linarith)
  simp [cap,fall,step01,stepFn,not_lt.mpr l] at hx

private lemma Kpos (a : Params) : 0 < K₀ a := by
  have := Gen.spacing_pos (show 2 < a.w.n by linarith [a.w.hn]) a.w.hm
  unfold K₀
  positivity

variable {a : Params} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}

lemma selected_inside {l : ℕ → ℝ} {o : Bool} (hr : 0 < a.R j)
    (sel : weight a l j p ν A o ≠ 0) :
    separated p a.η (ν.2.1 ∪ A) ∧ (∀ x ∈ A, x.1 ∈ polygon a j p ν) ∧
    ∀ y ∈ polygon a j p ν, ‖liftAt p ν.1 y-ν.1‖ ≤ 2*(K₀ a*a.R j) := by
  have witness {ι : Type} {f : ι → ℝ} (h : max 0 (∑' i, f i) ≠ 0) : ∃ i, f i ≠ 0 := by
    by_contra! z
    simp [z] at h
  unfold weight at sel
  dsimp only at sel
  obtain ⟨X,h⟩ := witness sel
  have pos := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1
  have comp := X.property
  refine ⟨comp.1,comp.2.2.2.1,fun y hy => inside_bound (by omega : 0 < 5*a.R j) ?_ hy.2⟩
  intro i hi
  have eq := mem_boundary.mp hi
  have bandi : i ∈ band a j := ⟨eq.ge,by omega⟩
  have mem : i ∈ (patch (a.R j) o).filter (· ∈ band a j) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_box.mpr (by omega),?_⟩,bandi⟩
    split <;> omega
  have ne : cap (K₀ a * a.R j) ‖X.val i-ν.1‖ ≠ 0 :=
    fun z => pos (Finset.prod_eq_zero mem z)
  rw [Function.comp_apply,← comp.2.2.2.2.2.1 i bandi]
  exact (cap_radius (mul_pos (Kpos a) (Nat.cast_pos.mpr hr)) ne).le

lemma lifted_distance (p : Period) (z x y : Plane) :
    sepDist p x y ≤ ‖liftAt p z x-liftAt p z y‖ := by
  unfold liftAt
  dsimp only
  rw [sub_sub_sub_comm,sub_eq_add_neg (x-y),neg_sub,← p.shift_sub]
  exact p.sep_le _ _ _

private lemma disc_cells {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) :
    ∃ I : Finset (ℤ × ℤ), (∀ z ∈ Local.square 0 L, cellIdx h z ∈ I) ∧
      (I.card : ℝ) ≤ (L/h+1)^2 := by
  let J := Finset.Icc 0 ⌊L/h⌋
  have size : (J.card:ℝ) ≤ L/h+1 := by
    have nn : 0 ≤ ⌊L/h⌋ := Int.floor_nonneg.mpr (by positivity)
    have e : (J.card:ℤ) = ⌊L/h⌋ + 1 := by unfold J; rw [Int.card_Icc]; omega
    exact (show (J.card:ℝ) = (⌊L/h⌋:ℝ)+1 by exact_mod_cast e).trans_le
      (add_le_add (Int.floor_le _) le_rfl)
  refine ⟨J ×ˢ J,fun z hz => ?_,by
    rw [Finset.card_product,Nat.cast_mul,← pow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) size 2⟩
  have mem (i : Fin 2) : ⌊z i/h⌋ ∈ J := by
    have g := hz i
    rw [PiLp.zero_apply,zero_add] at g
    exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg g.1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right g.2.le hh.le)⟩
  exact Finset.mem_product.mpr ⟨mem 0,mem 1⟩

lemma packing_disc {η R : ℝ} {z : Plane} (hη : 0 < η) (hR : 0 < R)
    (sep : separated p η A) (close : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ R) :
    (A.card:ℝ) ≤ (4*R/(η/2)+1)^2 := by
  obtain ⟨M,mem,c⟩ := disc_cells (half_pos hη) (show 0 ≤ 4*R by positivity)
  let y := fun x : Plane × Bits => liftAt p z x.1 - z + !₂[2*R,2*R]
  have g (x) (hx : x ∈ A) : y x ∈ Local.square 0 (4*R) := by
    intro i
    have b := (PiLp.norm_apply_le (liftAt p z x.1-z) i).trans (close x hx)
    rw [Real.norm_eq_abs] at b
    have e : (!₂[2*R,2*R] : Plane) i = 2*R := by fin_cases i <;> rfl
    simp only [y,PiLp.add_apply,PiLp.zero_apply]
    constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun x => cellIdx (η/2) (y x)) (fun x hx => mem _ (g x hx)) ?_)) c
  intro x hx u hu e
  have l := norm_sq_lt_of_cellIdx_eq (half_pos hη) e
  unfold y at l
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at l
  by_contra n
  have d := (sep x hx u hu n).trans_le (lifted_distance p z _ _)
  nlinarith

def CostScale (a : Params) := (8*K₀ a/(a.η/2)+1)^2

lemma selection_card {l : ℕ → ℝ} {o : Bool} (hη : 0 < a.η) (hr : 0 < a.R j)
    (sel : weight a l j p ν A o ≠ 0) :
    (A.card:ℝ) ≤ CostScale a * (a.R j:ℝ)^2 := by
  obtain ⟨h,mem,b⟩ := selected_inside hr sel
  have sep : separated p a.η A := fun x hx y hy =>
    h x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  have k := Kpos a
  have t : (1:ℝ) ≤ a.R j := by exact_mod_cast hr
  refine (packing_disc (z := ν.1) (R := 2*(K₀ a*a.R j)) hη (by positivity) sep
    (fun x hx => b x.1 (mem x hx))).trans ?_
  rw [CostScale,← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [show 4 * (2 * (K₀ a * (a.R j:ℝ))) / (a.η / 2) =
    8*K₀ a/(a.η/2)*(a.R j:ℝ) by ring,add_mul,one_mul]
  exact add_le_add le_rfl t

def ChangeSize (r : Run) :=
  ∀ j, ∀ p ν A D, r.old j p ν A ≠ 0 → r.refill j p ν D ≠ 0 →
    (A.card:ℝ) + D.card ≤ r.a.C * (r.a.R j:ℝ)^2

lemma size_of_scale (hη : 0 < a.η) (ha : Numeric a) (hC : 2*CostScale a ≤ a.C)
    (U : Correction) : ChangeSize (run a U) := by
  intro j p ν A D u v
  have rp : 0 < (a.R j:ℝ) := by nlinarith [ha.span j,Nat.cast_nonneg (α := ℝ) j]
  have hr := Nat.cast_pos.mp rp
  change old a (run a U).spacing j p ν A ≠ 0 at u
  change weight a (run a U).spacing j p ν D false ≠ 0 at v
  have x := selection_card hη hr (div_ne_zero_iff.mp u).1
  have y := selection_card hη hr v
  change (A.card:ℝ) + D.card ≤ a.C * (a.R j:ℝ)^2
  linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (a.R j:ℝ))]

theorem change_size : Uniform D fun r _ => ChangeSize r := by
  intro w
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 23 < 26) (2*(8*K/(η/2)+1)^2)] with h b
  exact .of_forall fun β t _ ha v _ U _ => size_of_scale v.2.2.1 ha b.le U

end Orient.Evo

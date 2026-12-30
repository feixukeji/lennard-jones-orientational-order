import Order.LocalHJetsLift

/-! Assemble the convolution and the independent retention average.
The powers below pay for at most eight kernel derivatives, eight
retention derivatives, and the plane energy on the retained disc. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C A B : Cloud} {M : ℝ}

lemma large (w : Window) (M : ℝ) :
    ∀ᶠ a in table w, 48*K₀ a < a.Lstar ∧ 16*M/a.η ≤ a.β ∧ 1+2^7*(M*2) ≤ a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 11 < 26)
    (48*(30*(1+Gen.spacing w.m w.n)))] with h long
  filter_upwards [eventually_ge_atTop (16*M/η),eventually_ge_atTop (1+2^7*(M*2))] with β b e
  exact fun _ _ => ⟨long,b,e⟩

private lemma derivative_cost {R η : ℝ} (hr : 1 ≤ R) (hp : 0 < η)
    (hm : 1 ≤ M) (size : 16*M/η ≤ R) :
    |(η/(8*R^6))⁻¹*(1+1/R^6)| * M ≤ R^7 := by
  have rp := zero_lt_one.trans_le hr
  have mp := zero_lt_one.trans_le hm
  have le : 1+1/R^6 ≤ 2 := by linarith [(div_le_one (by positivity : 0 < R^6)).mpr (one_le_pow₀ hr)]
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (η/(8*R^6))⁻¹*2*M := by gcongr
    _ = R^6*(16*M/η) := by field_simp; norm_num
    _ ≤ R^6*R := mul_le_mul_of_nonneg_left size (by positivity)
    _ = _ := (pow_succ _ 6).symm

private lemma count (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hs : separated p a.η (C ∪ A)) (dom : ∀ i ∈ C ∪ A, i.1 ∈ p.domain)
    (near : ∀ i ∈ A, ‖liftAt p z i.1-z‖ ≤ 2*(3*K₀ a*a.R j))
    (hb : B ⊆ nearby p z (3*K₀ a*a.R j) C) :
    (B ∪ A).card ≤ (a.R j)^3 := by
  have sub : B ∪ A ⊆ C ∪ A :=
    Finset.union_subset_union (hb.trans (Finset.filter_subset _ _)) (Finset.Subset.refl A)
  have sep : separated p a.η (B ∪ A) := fun _ hx _ hy => hs _ (sub hx) _ (sub hy)
  have eq : (up p z (B ∪ A)).card = (B ∪ A).card :=
    Finset.card_image_of_injOn (up_inj (z := z) (fun i hi => dom i (sub hi)))
  rw [← eq]
  refine s.card n v (z := z) (up_sep sep z) ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  change ‖liftAt p z i.1-z‖ ≤ _
  rw [show (6:ℝ)*K₀ a*a.R j = 2*(3*K₀ a*a.R j) by ring]
  rcases Finset.mem_union.mp hi with h|h
  · exact (Finset.mem_filter.mp (hb h)).2
  exact near i h

private lemma term_bound (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) (hm : 1 ≤ M) (shape : Shape M 8 (kernel 1))
    (large : 16*M/a.η ≤ a.β) (hs : separated p a.η (C ∪ A))
    (dom : ∀ i ∈ C ∪ A, i.1 ∈ p.domain)
    (near : ∀ i ∈ A, ‖liftAt p z i.1-z‖ ≤ 2*(3*K₀ a*a.R j))
    (hb : B ⊆ nearby p z (3*K₀ a*a.R j) C) (moving : Bool) (X : Cloud) :
    let R := (a.R j:ℝ)
    Bound X 8 (term a ((run a U).U j) (a.R j) p z C A moving B) ((R^7)^8*(4*R^8)) := by
  intro R
  let I := B ∪ A
  let r := a.η/(8*R^6)
  have sub : I ⊆ C ∪ A :=
    Finset.union_subset_union (hb.trans (Finset.filter_subset _ _)) (Finset.Subset.refl A)
  have sep : separated p a.η I := fun _ hx _ hy => hs _ (sub hx) _ (sub hy)
  have η := v.2.2.1
  have hr : 1 ≤ R := s.one n j
  have rp := zero_lt_one.trans_le hr
  have move := centre_moves (a.R j) p z C moving (sites_inj η sep)
  have cost := derivative_cost hr η hm (large.trans (radius_ge n j))
  have jet := smooth_integral (K := 4*R^8)
    (difference_local (a := a) (hi.1 j le_rfl).1 (a.R j) I B)
    (by positivity) (difference_bound a _ _ I B) (by unfold r; positivity : 0 < r) hm shape
    (one_le_pow₀ hr) cost move X
  refine jet.congr ?_
  filter_upwards [affine_sep η sep z C moving (fun i h => dom i (sub h))] with u hu
  exact (conv_formula s n v hi z B A (affine p z C moving u) hu.1 (fun _ => rfl)
    hu.2 (count s n v hs dom near hb)).symm

theorem estimate (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) (hm : 1 ≤ M) (shape : Shape M 8 (kernel 1))
    (cut : Shape M 8 cutoff) (large : 48*K₀ a < a.Lstar ∧ 16*M/a.η ≤ a.β ∧ 1+2^7*(M*2) ≤ a.β)
    (hp : a.radius j ≤ p.L) (hs : separated p a.η (C ∪ A))
    (dis : Disjoint C A) (dom : ∀ i ∈ C ∪ A, i.1 ∈ p.domain)
    (inside' : ∀ i ∈ A, ‖liftAt p z i.1-z‖ ≤ 2*K₀ a*a.R j)
    (moving : Bool) (X : Cloud) :
    let r := run a U
    Bound X 8 (fun u => localH a r.U j p (z,Run.move p u C,0)
      (if moving then Run.move p u A else A)) ((a.R j:ℝ)^73) := by
  intro r
  let R := (a.R j:ℝ)
  let L := 3*K₀ a*R
  let T := nearby p z L C
  have hr : 1 ≤ R := s.one n j
  have rp := zero_lt_one.trans_le hr
  have eta := v.2.2.1
  have lp : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (K_large a)) hr
  have long : 2*L < p.L/8 := by
    have h : 48*K₀ a*R < p.L := (mul_lt_mul_of_pos_right large.1 rp).trans_le hp
    unfold L
    linarith only [h]
  have near (i) (hi : i ∈ A) : ‖liftAt p z i.1-z‖ ≤ 2*L := by
    have kp := zero_lt_one.trans_le (K_large a)
    unfold L R
    linarith only [inside' i hi,mul_pos kp rp]
  have eq := local_eq r.U long (zero_lt_one.trans_le lp) eta hs dis dom near moving
  have sub : T ⊆ C ∪ A := (Finset.filter_subset _ _).trans Finset.subset_union_left
  have inj : InjOn Prod.fst (T : Set Particle) := (sites_inj eta hs).mono fun _ h => sub h
  have ret := retain_bound cut hm lp X p z
  have frozen (i) (_ : i ∈ T) (o : Dir) (ne : i.1 ≠ o.1) (u t) :
      retain p z L i (line u o t) = retain p z L i u := by
    simp only [retain,line,Function.update_of_ne ne]
  have b := mix_bound (X := X) (I := T) (k := 8) (K := (R^7)^8*(4*R^8))
    (p := retain p z L) (F := term a (r.U j) (a.R j) p z C A moving)
    le_rfl (zero_le_one.trans hm) (by positivity) (large.2.2.trans (radius_ge n j)) inj
    (fun _ => step_range _) frozen (fun i _ => ret i)
    (fun B hb => term_bound s n v hi hm shape large.2.1 hs dom near hb moving X)
  refine (b.weaken ?_).congr eq.symm
  have h4 : 4 ≤ R := (by norm_num : (4:ℝ) ≤ 10^10).trans (s.large.trans (radius_ge n j))
  change R^8*((R^7)^8*(4*R^8)) ≤ R^73
  exact (show R^8*((R^7)^8*(4*R^8)) = 4*R^72 by ring).le.trans
    ((mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ R^72)).trans_eq (pow_succ' _ 72).symm)

end Orient.Swap.Jet.LocalBound

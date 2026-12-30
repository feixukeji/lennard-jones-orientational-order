import Orient.Swap.Str.Ideal

/-! Uniform probability of the position test, including all supplied
sites of the auxiliary period. The full readout on the enlarged square
is the periodic extension (an edge is counted at most four times). -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def proxy (R : ℕ) := (495+4*(Nat.clog 2 R:ℝ))^2
def displacement (R : ℕ) := (R:ℝ)^(1/8:ℝ)
def tailSize (c : ℝ) (R : ℕ) := c*((displacement R)^2/2)/proxy R

variable {R : ℕ} {c : ℝ}

lemma point_dual (hr : 0 < R) {p : Lattice} (hp : p ∈ Concrete.square (100*R)) (z : Patch) :
    ‖z p‖^2 ≤ proxy R * control R z := by
  have u : rad p ≤ 50*R := by
    rw [Concrete.square,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico] at hp
    unfold rad
    omega
  obtain ⟨n,h,lo,hi⟩ := doubles (h := 1) hr (u := Nat.clog 2 R)
    (by rw [mul_one]; exact Nat.le_pow_clog (by decide) _)
  have b := average_dual (D := {p}) hr u Nat.one_pos
    (by simp [around_iff,rad]) (by simp) lo hi z
  have m : mean {p} z = z p := by simp [mean]
  rw [m] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ control R z from
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  unfold proxy
  gcongr

lemma tail_small (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, 40000*(R:ℝ)^2*Real.exp (-tailSize c R) ≤ 1/4 := by
  let C : ℝ := 160000*(Nat.factorial 12:ℝ)*2^12*495^24/c^12
  filter_upwards [grow ⌈C⌉₊ 24,eventually_gt_atTop 0] with R hg hr
  have g : C*(1+12*(Nat.clog 2 R:ℝ))^24 ≤ R :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)).trans (by exact_mod_cast hg)
  have m : (proxy R)^12 ≤ 495^24*(1+12*(Nat.clog 2 R:ℝ))^24 := by
    rw [proxy,← pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 R)]
  have pow : ((displacement R)^2)^12 = (R:ℝ)^3 := by
    rw [displacement,← pow_mul,← Real.rpow_mul_natCast (by positivity),
      show (1/8:ℝ)*((2*12:ℕ):ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  have b : 160000*(R:ℝ)^2 ≤ Real.exp (tailSize c R) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (tailSize c R)
      (by unfold tailSize proxy; positivity) 12)
    rw [tailSize,div_pow,mul_pow,div_pow,pow]
    have n : 0 < proxy R := by unfold proxy; positivity
    have bg : 160000*(Nat.factorial 12:ℝ)*2^12*(proxy R)^12 ≤ c^12*R := by
      unfold C at g
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at g
      linarith only [g,mul_le_mul_of_nonneg_left m
        (by positivity : 0 ≤ 160000*(Nat.factorial 12:ℝ)*2^12)]
    field_simp
    linarith only [bg]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

variable {a : Params} {j d : ℕ} {G : Gibbs d}

def Positions (Y : Ideal a j G c) :=
  {x | ∀ v ∈ Concrete.square (a.M j), ‖Y.read x v‖ ≤ displacement (a.R j)}

lemma pos_meas (Y : Ideal a j G c) : MeasurableSet (Positions Y) := by
  have m (v) : Measurable (fun x => Y.read x v) := (measurable_pi_apply v).comp Y.meas
  simp only [Positions,ofPred_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    measurableSet_le (m v).norm measurable_const

lemma pos_site (mt : MidpointTransport) (Y : Ideal a j G c) (hc : 0 < c)
    (hr : 0 < a.R j) {v : Lattice} (hv : v ∈ Concrete.square (a.M j)) :
    G.P.real {x | displacement (a.R j) < ‖Y.read x v‖} ≤
      4*Real.exp (-tailSize c (a.R j)) := by
  let R := a.R j
  let f (i : Fin 2) (x) := Y.read x v i
  let S := fun i => {x | (displacement R)^2/2 ≤ (f i x)^2}
  have p : 0 < proxy R := by unfold proxy; positivity
  have b (i) : G.P.real (S i) ≤ 2*Real.exp (-tailSize c R) := by
    have m : Measurable (fun x => Y.read x v) := (measurable_pi_apply v).comp Y.meas
    have t := G.square_tail mt hc Y.strong (f := f i) (by unfold f; fun_prop)
      (Y.integrable v i) (Y.center v i) p (fun x y => by
        have z := point_dual hr hv (Y.read x - Y.read y)
        have u := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ((Y.read x-Y.read y) v) i) 2
        rw [Real.norm_eq_abs,sq_abs] at u
        exact u.trans (z.trans (mul_le_mul_of_nonneg_left (Y.dominates x y) p.le)))
      (by positivity : 0 ≤ (displacement R)^2/2)
    simpa only [tailSize,neg_mul,neg_div] using t
  have sub : {x | displacement R < ‖Y.read x v‖} ⊆ S 0 ∪ S 1 := by
    intro x hx
    have z := pow_lt_pow_left₀ (show displacement R < ‖Y.read x v‖ from hx)
      (by unfold displacement; positivity) (by decide : (2:ℕ) ≠ 0)
    rw [norm_sq_coord] at z
    simp only [S,f,mem_union,mem_ofPred_eq]
    by_contra! g
    linarith
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (b 0) (b 1)).trans_eq (by unfold R; ring)))

theorem position_mass (mt : MidpointTransport) (Y : Ideal a j G c) (hc : 0 < c)
    (hr : 0 < a.R j)
    (large : 40000*(a.R j:ℝ)^2*Real.exp (-tailSize c (a.R j)) ≤ 1/4) :
    3/4 ≤ G.P.real (Positions Y) := by
  let V := Concrete.square (a.M j)
  let S (v) := {x | displacement (a.R j) < ‖Y.read x v‖}
  have eq : (Positions Y)ᶜ = ⋃ v ∈ V, S v := by
    ext x
    simp [Positions,V,S]
  have count : (V.card:ℝ) = (100*(a.R j:ℝ))^2 := by
    have c : V.card = (a.M j)^2 := by
      simp only [V,Concrete.square,Finset.card_product,Int.card_Ico,pow_two]
      congr 1 <;> omega
    rw [c,Params.M]
    push_cast
    rfl
  have t : G.P.real (Positions Y)ᶜ ≤ 1/4 := by
    rw [eq]
    refine (measureReal_biUnion_finset_le V S).trans
      ((Finset.sum_le_card_nsmul V _ _ (fun i hi => pos_site mt Y hc hr hi)).trans ?_)
    rw [nsmul_eq_mul,count]
    exact le_trans (le_of_eq (by ring)) large
  rw [probReal_compl_eq_one_sub (pos_meas Y)] at t
  linarith

end Orient.Swap.Str

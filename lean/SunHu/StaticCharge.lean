import SunHu.StaticPairs

/-! One witness edge per passing star, with uniform multiplicity.
The surrounding configuration is arbitrary, including at the exterior
of the conditional square. -/
open LJ LJ.Low LJ.Local LJ.LowStatement MeasureTheory Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Thermal

variable {p : Powers} {k s : ℕ} {t l q : ℝ} {S : Config} {x : Fin k → Plane} (A : Pairs p)

theorem witness {Y : Config} (h : good l q Y) (e : delta l q Y ≠ 0) :
    let B := insert 0 ((ringWindow l).points Y)
    ∃ a ∈ B, ∃ b ∈ B, delta l q Y = |‖a-b‖^2/l^2-1| := by
  have m : delta l q Y ∈ errors l ((ringWindow l).points Y) := by
    rw [delta,ite_eq_left h]
    exact max'_mem _ _
  obtain ⟨v,b,g⟩ := mem_image.mp ((mem_insert.mp m).resolve_left e)
  rcases mem_union.mp b with s|s
  · exact ⟨v,mem_insert_of_mem s,0,mem_insert_self _ _,by rw [sub_zero,g]⟩
  obtain ⟨z,hz,d⟩ := mem_biUnion.mp s
  obtain ⟨u,hu,rfl⟩ := mem_image.mp d
  exact ⟨u,mem_insert_of_mem (mem_filter.mp hu).1,z,mem_insert_of_mem hz,g.symm⟩

def localRows (l q : ℝ) (s : ℕ) (Y : Config) (x : Fin k → Plane) (i : Fin k) :=
  touched l q s Y {x i-Local.dg (margin l)}

theorem row_card (l q : ℝ) (lp : 0 < l) (s : ℕ) (Y : Config)
    (x : Fin k → Plane) (i : Fin k) :
    (localRows l q s Y x i).card ≤ good_packing.choose := by
  simpa only [localRows,card_singleton,mul_one] using good_packing.choose_spec Y l q lp s
    {x i-Local.dg (margin l)}

theorem row_charge (h : 0 < t) (qn : 0 ≤ q) (b : q ≤ 1/50) (inj : Function.Injective x)
    {y : Plane} (m : y ∈ (tile s).points (sample (p.ell t) s S x)) :
    let Y := sample (p.ell t) s S x
    strength p A * Rigid.error (p.ell t) q Y y ≤
      ∑ i, if y ∈ localRows (p.ell t) q s Y x i then ∑ j, cost A t x i j else 0 := by
  intro Y
  have a (i) : 0 ≤ ∑ j, cost A t x i j := sum_nonneg (fun j _ => cost_nn A h inj i j)
  have v : ∀ i : Fin k, 0 ≤
      (if y ∈ localRows (p.ell t) q s Y x i then ∑ j, cost A t x i j else 0) :=
    fun i => by split <;> simp [a]
  by_cases e : delta (p.ell t) q (Y.shift (-y)) = 0
  · rw [Rigid.error,e,zero_pow two_ne_zero,mul_zero]
    exact sum_nonneg fun i _ => v i
  have d : good (p.ell t) q (Y.shift (-y)) := by
    by_contra f
    exact e (by rw [delta,ite_eq_right f])
  obtain ⟨a,ha,z,hz,f⟩ := witness d e
  obtain ⟨i,ei,hi⟩ := valid_index (p.ell_pos h) m ha
  obtain ⟨j,ej,_⟩ := valid_index (p.ell_pos h) m hz
  have p₁ : x i-x j = a-z := by rw [ei,ej,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  have ok : lengthOK (p.ell t) (1/50) (x i-x j) := by
    rw [lengthOK,p₁,←f]
    exact ((delta_cut qn _).mpr (.inr d)).trans b
  have mem : y ∈ localRows (p.ell t) q s Y x i :=
    mem_filter.mpr ⟨m,fun u => (u _ (mem_singleton_self _)).not_ge hi,d⟩
  apply le_trans _ (single_le_sum (f:=fun i => if y ∈ localRows (p.ell t) q s Y x i then
    ∑ j, cost A t x i j else 0) (fun i _ => v i) (mem_univ i))
  rw [ite_eq_left mem]
  apply le_trans _ (single_le_sum (fun j _ => cost_nn A h inj i j) (mem_univ j))
  rw [Rigid.error,f,←p₁]
  exact cost_bound A h i j ok

def block (l q : ℝ) (s : ℕ) (Y : Config) :=
  Rigid.total (Rigid.error l q) (tile s) (interior l Y)

def price (A : Pairs p) := strength p A / (16*((good_packing.choose:ℝ)+1))
theorem price_pos : 0 < price A := by
  have := strength_pos A
  unfold price
  positivity

theorem charge (h : 0 < t) (b : 0 ≤ q) (small : q ≤ 1/50) (inj : Function.Injective x)
    (s : ℕ) (S : Config) :
    price A * block (p.ell t) q s ((S.out (Local.square 0 (side (p.ell t) s))).add x)
      ≤ U p t x/8 := by
  let Y := sample (p.ell t) s S x
  let l := p.ell t
  let H := (tile s).points Y
  let J := good_packing.choose
  let W (i : Fin k) := ∑ j, cost A t x i j
  have v (i) : 0 ≤ W i := sum_nonneg fun j _ => cost_nn A h inj i j
  have k₁ : strength p A * (∑ y ∈ H, Rigid.error l q Y y) ≤ (J:ℝ)*(2*U p t x) := by
    rw [mul_sum]
    apply (sum_le_sum fun y a => row_charge A h b small inj (S:=S) (s:=s) a).trans
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (cost_total A t x) (Nat.cast_nonneg J))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (v i)
    apply Nat.cast_le.mpr
    apply le_trans _ (row_card l q (p.ell_pos h) s Y x i)
    exact card_le_card fun _ m => (mem_filter.mp m).2
  change price A * (∑ y ∈ H, Rigid.error l q Y y) ≤ _
  rw [price,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold J at k₁
  linarith [U_nn A h inj]

end SunHu.Thermal

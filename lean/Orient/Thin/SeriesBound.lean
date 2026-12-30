import Orient.Thin.Grid
import Orient.Thin.MarkedSum

/-! From finite differences of individual connected coefficients to
uniform mixed-operation bounds on the logarithm. -/
noncomputable section
open MeasureTheory Filter Topology LJ
open scoped Classical
namespace Orient.Thin.Cluster
variable {w : Window} {η β μ C : ℝ} {p : Period} {k r : ℕ}
  {x : Args k} {L : Grid k} {o : Fin r → Op k}

def Room (η : ℝ) (p : Period) (x : Args k) (L : Grid k) :=
  radius L < 1/4 ∧ ∀ z, ‖z-x‖ ≤ radius L → z ∈ sectorSet η p k

def rootedFn (w : Window) (β μ η : ℝ) (p : Period) {n : ℕ}
    (y : Args (n+1)) (x : Args k) (A : Finset (Fin k)) :=
  fullRoot (density w β μ η p x A) y 0

def Pointwise (w : Window) (η C : ℝ) : Prop :=
  ∀ {p : Period}, 4 < p.L → ∀ {β μ : ℝ}, 8 ≤ β → μ ≤ w.hi →
    ∀ {k : ℕ} {x : Args k} {L : Grid k}, Room η p x L → L.length ≤ 7 →
    ∀ (n : ℕ) (y : Args (n+1)), Function.Injective y → (∀ i, y i ∈ p.domain) →
    ∀ A, |delta L (rootedFn w β μ η p y) x A| ≤
      ((C * Real.exp (-β))^(n+1) * ((n+1 : ℕ) : ℝ)^L.length) *
        marked p x (L.map Prod.fst) 0 y

def growth (C : ℝ) := C * 2^14 * Real.exp 1 * leafCost 7

lemma growth_pos (h : 0 < C) : 0 < growth C := by
  have := leafCost_pos 7
  unfold growth
  positivity

lemma tree_count {T : ℝ} (hC : 0 < C) (hT : 0 ≤ T) (hr : r ≤ 7) (n : ℕ) (β : ℝ) :
    ((C * Real.exp (-β))^n * (n:ℝ)^r) *
        ((n:ℝ)^n * ((n:ℝ)^r * (leafCost r ^ n * T))) / n.factorial ≤
      (growth C * Real.exp (-β))^n * T := by
  have h1 : (n:ℝ)^n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  have h2 : (n:ℝ)^r * (n:ℝ)^r ≤ ((2:ℝ)^14)^n := by
    have hle : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    rw [← pow_add,← pow_mul,mul_comm 14, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hle _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
  have hc := cost_pos
  have hl : leafCost r ≤ leafCost 7 := by
    unfold leafCost; gcongr; norm_num
  have := leafCost_pos r
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul h2 h1 (by positivity) (by positivity))
      (pow_le_pow_left₀ (leafCost_pos r).le hl n) (by positivity) (by positivity))
    (by positivity : 0 ≤ (C * Real.exp (-β))^n)) hT
  unfold growth
  simp only [mul_pow] at hh ⊢
  convert hh using 1 <;> ring

theorem contribution_delta (hs : Suitable w η) (hc : 0 < C) (h : Pointwise w η C)
    (hp : 4 < p.L) (hb : 8 ≤ β) (hm : μ ≤ w.hi) (hr : 1 ≤ r) (hr' : r ≤ 7)
    (hd : Room η p x L) (ho : L.map Prod.fst = List.ofFn o) (n : ℕ) (A : Finset (Fin k)) :
    |delta L (contribution w β μ η p n) x A| ≤
      (growth C * Real.exp (-β))^(n+1) * tree (some p) x o := by
  let F : Args (n+1) → SectorFn k := rootedFn w β μ η p
  have h1 := delta_integral (L := L) (A := A) (ν := productLaw p (Fin (n+1)))
    (F := F) (x := x) (fun z hz B => ((profile hs hp (by linarith) hm (hd.2 z hz) B).root_nice 0))
  have hlen : L.length = r := by simpa using congrArg List.length ho
  let c := (C * Real.exp (-β))^(n+1) * ((n+1 : ℕ) : ℝ)^r
  have he : ∀ᵐ y ∂productLaw p (Fin (n+1)), |delta L (F y) x A| ≤
      c * marked p x (List.ofFn o) 0 y := by
    filter_upwards [product_ae p (n+1)] with y hy
    have hh := h hp hb hm hd (hlen.trans_le hr') n y hy.1 hy.2 A
    rw [ho,hlen] at hh
    exact hh
  have h2 := marked_norm hp hr x o 0 h1.1.meas (by unfold c; positivity : 0 ≤ c) he
  simp only [Fintype.card_fin] at h2
  change |delta L (fun z B => (∫ y, F y z B ∂productLaw p (Fin (n+1))) / (n+1).factorial) x A| ≤ _
  rw [delta_div,h1.2,abs_div,Nat.abs_cast]
  exact (div_le_div_of_nonneg_right h2 (by positivity)).trans
    (tree_count hc (tree_nonneg _ _ _) hr' (n+1) β)

theorem periodic_ops (hs : Suitable w η) (hc : 0 < C) (h : Pointwise w η C)
    (hb : 8 ≤ β) (hb' : ratio β < 1) (hg : growth C * Real.exp (-β) ≤ 1/2)
    (hm : μ ≤ w.hi) (hr : 1 ≤ r) (hr' : r ≤ 7) :
    opBound η 5 (canonical w β μ η) r (2 * growth C * Real.exp (-β)) false := by
  rintro (_|p) hp
  · contradiction
  change 5 ≤ p.L at hp
  have hp' : 4 < p.L := by linarith
  intro k x σ o ho
  have hx : x ∈ sectorSet η p k := ho.1
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (sector_open _ _ _) x hx
  have hf : SmoothOn (List.ofFn o).length (sectorSet η p k)
      (sector (some p) (canonical w β μ η) σ) := by
    intro A
    exact (sector_open _ _ _).contDiffOn_iff.mpr fun z hz =>
      (sector_smooth w hp' (by linarith : 0 < β) hs.1 (by linarith [hs.2.1])
        μ (plane w β μ η) σ A hz).of_le (by simp)
  refine mixed_of_delta (sector_open _ _ _) hx hf (lt_min hR (by norm_num : (0:ℝ) < 1/4))
    fun L hL hsmall => ?_
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hsmall
  have hd : Room η p x L := ⟨h2,fun z hz => hsub (Metric.mem_ball.mpr
    (by rw [dist_eq_norm]; exact hz.trans_lt h1))⟩
  let a := growth C * Real.exp (-β)
  have ha : 0 < a := mul_pos (growth_pos hc) (Real.exp_pos _)
  have hsum := delta_hasSum (L := L) (x := x) (A := Finset.univ)
    (F := contribution w β μ η p) (f := sector (some p) (canonical w β μ η) σ)
    (fun z hz => expansion hs hp' (by linarith) hb' hm (hd.2 z hz) σ)
  rw [← Real.norm_eq_abs, mul_assoc 2]
  refine hsum.norm_le_of_bounded
    ((hasSum_geometric_two.mul_right a).mul_right (tree (some p) x o)) ?_
  intro n
  rw [Real.norm_eq_abs]
  refine (contribution_delta hs hc h hp' hb hm hr hr' hd hL n _).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hg n) ha.le) (tree_nonneg _ _ _)

end Orient.Thin.Cluster

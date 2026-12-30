import Order.CloseVolume

noncomputable section
open LJ Filter Topology
open scoped Classical
namespace Orient.Thin.Cluster

def DiscTerms (w : Window) (η C D : ℝ) :=
  ∀ {β μ : ℝ}, 8 ≤ β → μ ≤ w.hi → ∀ p q : Period, 32 ≤ p.L → p.L ≤ q.L →
    ∀ z : Plane, ∀ R : ℝ, 4*R < p.L → ∀ {k : ℕ} {x : Args k} {u : Step k},
      (∀ i, dist (x i) z < R-3) → Room η p x [u] → Room η q x [u] →
      ∀ j : ℕ, let n := j+1
      |endpoints u (contribution w β μ η p j) x Finset.univ -
        endpoints u (contribution w β μ η q j) x Finset.univ| ≤
        (C * Real.exp (-2*β))^n * (n:ℝ)^n * (n:ℝ)^4 * (leafCost 1)^n *
          (D * β / p.L^4) / n.factorial

private lemma disc_term_bound {C D β : ℝ} (hc : 0 < C) (hd : 0 < D) (hb : 0 ≤ β)
    (hg : growth C * Real.exp (-β) ≤ 1/2) (p : Period) (j : ℕ) :
    let n := j+1
    (C * Real.exp (-2*β))^n * (n:ℝ)^n * (n:ℝ)^4 * (leafCost 1)^n *
        (D * β / p.L^4) / n.factorial ≤
      (1/2:ℝ)^j * (growth C * D * Real.exp (-β) / p.L^4) := by
  let n := j+1
  have hl : leafCost 1 ≤ leafCost 2 := by
    have := cost_pos
    unfold leafCost
    gcongr <;> norm_num
  have ht := tree_count (r := 2) hc (show 0 ≤ D * β / p.L^4 by positivity) (by norm_num) n (2*β)
  rw [← neg_mul] at ht
  have hC := growth_pos hc
  have ha : growth C * Real.exp (-2*β) ≤ 1/2 := by
    refine le_trans ?_ hg
    gcongr
    linarith
  -- Use one of the j+1 exponential factors to absorb β.
  have he : Real.exp (-2*β) * β ≤ Real.exp (-β) := by
    have hβ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp β)
    refine (mul_le_mul_of_nonneg_left hβ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show -2*β+β = -β by ring]
  have := leafCost_pos 1
  calc
    _ ≤ (C * Real.exp (-2*β))^n * (n:ℝ)^n * (n:ℝ)^4 * (leafCost 2)^n *
        (D * β / p.L^4) / n.factorial := by gcongr
    _ ≤ (growth C * Real.exp (-2*β))^n * (D * β / p.L^4) := le_trans (le_of_eq (by ring)) ht
    _ = (growth C * Real.exp (-2*β))^j *
        (growth C * D * (Real.exp (-2*β) * β) / p.L^4) := by
          unfold n
          rw [pow_succ]
          ring
    _ ≤ _ := by gcongr

theorem sum_disc_terms {w : Window} {η C D : ℝ} (hs : Suitable w η)
    (hc : 0 < C) (hd : 0 < D) (h : DiscTerms w η C D) :
    ∃ E β₀ : ℝ, 0 < E ∧ 0 < β₀ ∧ DiscEstimate w η E β₀ := by
  obtain ⟨β₁,_,hr⟩ := ratio_small
  have t : Tendsto (fun β : ℝ => growth C * Real.exp (-β)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (growth C)
  obtain ⟨β₂,hg⟩ := eventually_atTop.mp
    (t.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  have hC := growth_pos hc
  refine ⟨2 * (growth C * D),max 8 (max β₁ β₂),by positivity,lt_max_of_lt_left (by norm_num),?_⟩
  intro β hβ μ hμ p q hp hpq z R hR k x u hx rp rq σ
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hβ
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb'
  have series (a : Period) (ha : 4 < a.L) (room : Room η a x [u]) :=
    delta_hasSum (L := [u]) (x := x) (A := Finset.univ)
      (F := contribution w β μ η a) (f := sector (some a) (canonical w β μ η) σ)
      (fun y hy => expansion hs ha (by linarith) (hr β hb₁) hμ.2 (room.2 y hy) σ)
  have s := (series p (by linarith) rp).sub (series q (by linarith) rq)
  rw [← Real.norm_eq_abs,mul_assoc 2,mul_div_assoc]
  refine s.norm_le_of_bounded (hasSum_geometric_two.mul_right _) ?_
  intro j
  rw [Real.norm_eq_abs]
  exact (h hb hμ.2 p q hp hpq z R hR hx rp rq j).trans
    (disc_term_bound hc hd (by linarith) (hg β hb₂) p j)

end Orient.Thin.Cluster

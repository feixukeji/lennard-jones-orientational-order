import Orient.Periodic
import Orient.Tail
import LJExp.Sharp

/-! §9.2, passage of the estimate and choice of uniform constants. -/
noncomputable section
open MeasureTheory Filter Topology Set LJ LJ.Local LJ.Exp
namespace Orient

theorem square_of_limits (lim : PeriodicLimit) {w : Window} {β t q C K ρ : ℝ}
    (hb : 0 < β) (ht : InWindow w t) (hq : 0 < q) (hq' : q < 1) (hc : 0 < C)
    (stat : ∀ P, Exp.IsGibbs w.m w.n β (Exp.muT w.m w.n t) P →
      ρ ≤ (∫ S, N 0 S ∂P) ∧ (∫ S, errorSq (ell w.m w.n t) q S ∂P) ≤ K/β)
    (p : ℕ → Period) (bad : ℕ → ℝ) (hp : Tendsto (fun j => (p j).L) atTop atTop)
    (he : Tendsto bad atTop (𝓝 0))
    (hf : ∀ s : ℕ, 0 < s → ∀ᶠ j in atTop,
      let P := (p j).gas w.m w.n β (Exp.muT w.m w.n t)
      loss (ell w.m w.n t) q s P ≤ C * ((∫ S, errorSq (ell w.m w.n t) q S ∂P) + 1/β + bad j)) :
    SquareInput w.m w.n β (Exp.muT w.m w.n t) (ell w.m w.n t) q ρ (C*(K+1)) := by
  have hℓ := ell_pos (show 2 < w.n by linarith [w.hn]) w.hm (show 0 < t by linarith [ht.1])
  obtain ⟨P,φ,hP,hφ,hs,herr⟩ := lim (μ := Exp.muT w.m w.n t) w.hn w.hm hb hℓ hq hq' p hp
  refine ⟨fun Q hQ => (stat Q hQ).1,P,hP, fun s h => ?_⟩
  have hle := le_of_tendsto_of_tendsto (hs s h)
    (((herr.add_const (1/β)).add (he.comp hφ.tendsto_atTop)).const_mul C)
    (hφ.tendsto_atTop.eventually (hf s h))
  exact hle.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left (stat P hP).2 (1/β)) 0) hc.le).trans_eq (by ring))

theorem main_of_finite (hf : FiniteOrder) (lim : PeriodicLimit) (st : StarEstimate) : Main := by
  intro m n hn hm lo hi hlo hhi
  let w : Window := ⟨m,n,lo,hi,hn,hm,hlo,hhi⟩
  obtain ⟨q₁,h₁,a⟩ := hf w
  obtain ⟨q₂,h₂,b⟩ := st w
  refine ⟨min (min q₁ q₂) (1/2),by positivity,fun q hq hq' => ?_⟩
  obtain ⟨hmin,hhalf⟩ := le_min_iff.mp hq'
  obtain ⟨h₁',h₂'⟩ := le_min_iff.mp hmin
  obtain ⟨C,B,hC,hB,hf'⟩ := a q hq h₁'
  obtain ⟨ρ,K,D,hρ,hK,hD,hs⟩ := b q hq h₂'
  let K' := C*(K+1)
  have hk : 0 < K' := by unfold K'; positivity
  refine ⟨4*K'/ρ,ρ^2,max (max B D) (8*K'/ρ),by positivity,by positivity,by positivity,
    fun β hβ μ hμ => ?_⟩
  obtain ⟨hbd,hbig⟩ := max_le_iff.mp hβ
  obtain ⟨hb,hd⟩ := max_le_iff.mp hbd
  have hn' : 2 < n := by linarith
  obtain ⟨t,⟨ht,rfl⟩,_⟩ := exists_unique_t hn' hm (hlo.trans_le hμ.1)
  have ht' : InWindow w t := ⟨ht,hμ⟩
  obtain ⟨p,bad,hp,he,h⟩ := hf' β hb t ht'
  exact ⟨t,ht,rfl,tailStep hn' hm (hB.trans_le hb) hρ hk hbig
    (square_of_limits lim (hB.trans_le hb) ht' hq (by linarith) hC (hs β hd t ht') p bad hp he h)⟩
end Orient

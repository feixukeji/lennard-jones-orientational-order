import Order.BalancedFrame

/-! The same intrinsic law appears for every deletion set. On the left
we retain the full linear response of the smooth energies and walls. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete FinVol

lemma force_payment {K M C D d k n x : ℝ}
    (hk : 0 < K) (hm : 0 < M) (hc : 0 < C) (hn : 0 ≤ n) (hd : 0 ≤ D)
    (hp : 0 ≤ d) (le : k ≤ d) (rot : x ≤ 588*M*D) (pay : K*(588*M+1) ≤ C/8) :
    C/2*(D+d) + C/8*d + K*(x+k+n) ≤ 3*C/4*(D+d+n) := by
  have base : K ≤ C/8 := by linarith only [pay,mul_pos hk hm]
  linarith only [mul_le_mul_of_nonneg_left rot hk.le,
    mul_le_mul_of_nonneg_right pay hd,mul_le_mul_of_nonneg_left le hk.le,
    mul_le_mul_of_nonneg_right base hp,mul_le_mul_of_nonneg_right base hn,
    mul_nonneg hc.le hd,mul_nonneg hk.le hd,mul_nonneg hc.le hn]

set_option maxHeartbeats 1800000 in
theorem linear_fibre (w : Window) :
    ∃ R T c C M : ℝ, 1 ≤ R ∧ 1 ≤ T ∧ 0 < c ∧ 0 < C ∧ 0 < M ∧ ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := D.run a U
      let B := D.book a U
      ∀ j, r.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q H,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q → Entropy (b := b) Q H →
      let y := ∫ x, x ∂Q
      let l := r.spacing j
      let L := B.walls r j p b y
      let I := testsAt r j p b y
      let D₀ := deviation p l a.analytic (b.placed p y)
      ∃ (G : Net b p y l a.analytic) (n : ℕ) (v : Copies b) (θ : G.Angles),
        8*2^n ≤ p.L ∧ p.L ≤ 16*2^n ∧ R ≤ 2^n/(2*l) ∧
        G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) ∧
        G.balanced θ ∧ G.rotationCost θ ≤ M*D₀ ∧
        (∀ s, 2 ≤ G.width s → G.fans.rotation θ s ^ 2 * (G.width s:ℝ)^4 ≤ M*G.nearby s) ∧
        ∀ skip : Finset (Fin L.length), (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤ →
        ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
          let K := G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k I
          Nonempty (MassPath K) ∧
          ∀ (P : MassPath K) t, 0 < t → t ≤ startMass (a.M j) →
            H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal +
              G.firstOrder r j θ R n k (probability (P.energy t)) ≤
              sitePart r j p b y + b.free*vibratingPart r j +
              3*a.C/4*(defects r j p b y + skip.card) + a.logErr j +
              t*fieldMoment (inputLaw b (G.toFrames θ) a.β Q) + ε := by
  obtain ⟨R,T,c,C,hr,ht,hc,hC,press⟩ := paired_pressure w
  obtain ⟨M,hm,angles⟩ := frame_range
  obtain ⟨K,hk,linear⟩ := Net.linear_pressure w R hc
  refine ⟨R,T,c,C,588*M,hr,ht,hc,hC,by positivity,?_⟩
  filter_upwards [press,angles w,linear,price_range w R,Net.depth_cost w (fun _ => K*(588*M+1)),
    domains w,free_uniform w,lemma42 w,analytic_range w]
    with a main frame compare size pay dom free code small
  intro num val cold U hu r B j inp γ lo hi p b Q H piece onP ent y l L I D₀
  obtain ⟨G,n,v,lower,upper,_,bound,h⟩ := main num val cold U hu j inp γ lo hi p b Q H piece onP ent
  have sp := (free num val cold U hu j inp).2
  have enc := code num val cold U hu j sp
  have mem : l ∈ interval a.w := dom.extend (Set.mem_image_of_mem _ (sp.1 j le_rfl).1)
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  obtain ⟨ref,card,pin,fixed,ok⟩ := Net.graph_fibre enc lo hi piece onP
  obtain ⟨_,_,_,_,sep,_⟩ := mean_geometry enc lo hi piece onP hl small.1 small.2
  obtain ⟨high,hL,_⟩ := period_size (r := r) num val sp ref mar
  have low : l ≤ p.L := by linarith only [high,hL]
  have big := Net.graph_radius hl ref upper (size.2.2.2.2 j).1
  obtain ⟨α,h₁,h₂,localBound⟩ := frame G hl pin fixed
  obtain ⟨θ,balanced,fit,turn⟩ := G.balanced_frame α
  have rot : G.rotationCost θ ≤ 588*M*D₀ := by
    unfold Net.rotationCost Net.totalTwist
    rw [turn]
    linarith only [fit,h₁,h₂]
  refine ⟨G,n,v,θ,lower,upper,big,bound false,balanced,rot,?_,?_⟩
  · rw [turn]
    exact fun s hs => (localBound s hs).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hm]) (G.nearby_nn s))
  intro skip finite ε he
  obtain ⟨J,sub,eq,cost⟩ := h skip finite
  filter_upwards [cost (G.toFrames θ) ε he] with k stage
  obtain ⟨path,⟨P'⟩,base⟩ := stage
  refine ⟨path,fun P t pos cap => ?_⟩
  have paired := base P P' t pos cap
  have price := compare r rfl j inp val cold.1 mem high G low ok card sep fixed pin
    T ht n v upper big bound hC k P pos θ J sub P'
  rw [eq] at price
  have nn : 0 ≤ D₀ := sum_nonneg fun _ _ => by split <;> positivity
  have fees := force_payment hk hm cold.2.1 (Nat.cast_nonneg (α := ℝ) skip.card) nn
    (by unfold Record.depth; positivity : 0 ≤ b.depth p l y)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity) :
      (b.fixed:ℝ) ≤ b.depth p l y) rot pay
  dsimp only at price
  change H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal ≤
    sitePart r j p b y + b.free*vibratingPart r j + a.C/2*(D₀+b.depth p l y) +
      a.C/8*b.depth p l y + a.logErr j + (P'.logZ t-P.logZ t) +
      t*fieldMoment (inputLaw b (G.toFrames θ) a.β Q) + ε at paired
  change _ ≤ sitePart r j p b y + b.free*vibratingPart r j +
    3*a.C/4*(D₀+b.depth p l y + skip.card) + a.logErr j +
    t*fieldMoment (inputLaw b (G.toFrames θ) a.β Q) + ε
  linarith only [paired,price,fees]

end Orient.Vib.Pinned

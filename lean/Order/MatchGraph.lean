import Order.GraphLayerWork

/-! A common layer for the pinned and the periodic Gibbs laws.
The reference torus carries the two local fields and the common
quadratic form. Only the left marginal pays for the graph forces. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

set_option maxHeartbeats 2400000 in
theorem match_graph (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ B₀ : ℝ → ℝ, (∀ d ≥ 1, 0 < B₀ d) ∧ ∀ᶠ a in table w, ∀ d ≥ 1, ∀ B ≥ B₀ d,
      34*262144 ≤ B → 49152 ≤ B*c → 49152 ≤ B*e →
      ∀ U H, Regular a.η H U → PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget →
      ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y l a.analytic} {m k n : ℕ} {I : Finset (TestIndex b m)} {v : Copies b},
      G.bounds false c C (G.smoothEnergy false a U R T v n) → 0 < C →
      ∀ path : MassPath (G.lattice (G.smoothEnergy false a U R T v n) a k I), ∀ ht : 0 < t,
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ {M L N : ℕ} {s : G.Sites} {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
        {h : Fin N ↪ Vib.Sites L} {C' : ℝ},
      16 ≤ M → 150*M ≤ G.distance s → G.distance s ≤ d*M → G.openAt s M →
      ∀ ref : Mod.Valid a U l e C' L, M ≤ L → 8*2^m ≤ L →
      R ≤ 2^n/(2*l) → (M:ℝ) ≤ 2^n/(2*l) → (M:ℝ) ≤ 2^n →
      ∀ j x x' : ℕ, x ≤ x' → 2*x' ≤ patchSize M →
      let D := enlarged (patchSize M) x'
      let S := enlarged (patchSize M) x
      ∀ p₀ : Frame D L, G.Reads D s f E → Covers D f h p₀.base →
      ∀ r, 1 ≤ r → 8*listRadius a*r ≤ M → (M:ℝ) ≤ (16384*listRadius a)*2^j*r →
      G.allTests s D (4*listRadius a*r) r I →
      ∀ ζ, (∀ v ∈ S, ζ v = 1) → (∀ v, ζ v^2 ≤ 1) →
      Protected D (4*listRadius a*r) ζ → (∀ v u, |ζ v-ζ u| ≤ (2048*2^j/M)*Block.distance v u) →
      Nonempty (Layer (path.chart ht E) (ref.chart m k ht (Mod.embed h))
        B M (√(2*t)) j (region S f) (region D f)) := by
  obtain ⟨P,hP,charge⟩ := smooth_charge w
  obtain ⟨δ,hδ,lower⟩ := Mod.short_form_lower w
  let A := max 2 (48/δ)
  have ha : 2 ≤ A := le_max_left ..
  have ac := (div_le_iff₀ hδ).mp (show 48/δ ≤ A from le_max_right ..)
  have ap : 0 < A := by linarith
  obtain ⟨F,hF,graph⟩ := graph_prices w hc ap hP
  obtain ⟨D₀,h₀,torus⟩ := force_prices w he ap hP
  refine ⟨fun d => max D₀ (F d),fun _ _ => lt_max_of_lt_left h₀,?_⟩
  filter_upwards [charge,lower,graph,torus,Mod.wall_rates w (half_pos hc),Mod.warm_box w,
    trace_table w 0 0] with a pay lo gf tf rate warm par
  intro d hd B hB floor high high' U H reg norm hn l mem b p y C t R T G m k n I v bound hC
    path ht card pin fixed charts M L N s f E h C' hm deep upper openP ref le big width fit span
    j x x' inc half D S p₀ read cov r hr room gap all ζ one unit safe lip
  obtain ⟨tor,gr⟩ := max_le_iff.mp hB
  have hl : 0 < l := by linarith only [ref.margin.eta,ref.margin.gap]
  have mp : 0 < M := by omega
  have price : 1 ≤ c*a.b^2/18432*a.β := by linarith only [rate.1]
  have large : 768 ≤ a.b^2*a.β := by
    have sq := pow_le_pow_left₀ (by norm_num) warm 2
    rw [mul_pow,sq_sqrt ref.margin.beta.le] at sq
    linarith only [sq]
  have hb := par.2.2.2
  have size : narrow D M := narrow_enlarged hm half
  have count : D.card ≤ M^2 := collar_count hm half
  have sub : Block.square (patchSize M) ⊆ S := by
    simpa only [enlarged,Nat.cast_zero,neg_zero,add_zero,Block.square,S] using
      (enlarge (n := patchSize M) (Nat.zero_le x))
  have live : D.Nonempty := (patch_nonempty M).mono (sub.trans (enlarge inc))
  have one' := fun i hi => one i (sub hi)
  have pos : 0 < weightSum D ζ := (weights_ok half one').1
  have width' : r ≤ M := by
    linarith only [room,hr,le_mul_of_one_le_left (zero_le_one.trans hr) hb]
  obtain ⟨fp,u,up,ub⟩ := gf d hd B gr U H reg norm hn l mem bound hC path ht card pin fixed
    ref.base ref.margin.beta price large charts mp upper openP size count read p₀ j r hb hr room
    gap all R n
  obtain ⟨gp,v',vp,vb⟩ := tf B tor U H reg norm hn l mem ref mp ht m k big count p₀ j r hr gap
  let V := path.chart ht E
  let W := ref.chart m k ht (Mod.embed h)
  refine chosen_layer hm ht half one' unit f V W floor high high'
    (graph_form bound hc hC path ht openP size.sub read)
    (torus_form ref ht p₀.fit cov m k) j S (graphTilt path t E)
    ⟨_,_,fp,gp⟩ ⟨u,v',up,vp⟩ ap ?_
  intro z _ mass Z
  let X := placed p₀ f E z.1
  let Y := p₀.extend Z
  let J := Mod.shortForm a U l r X (X-Y)
  let Q := p₀.lift ζ • Y
  let K : ℝ := 2048*2^j/M
  let α := Block.components D Z
  let Xw := p₀.wallRows a k m (4*listRadius a*r) r X
  let Yw := p₀.multipliers a m k z.2
  let cost := listFactor (listRadius a)
  have hk : 0 < K := by unfold K; positivity
  have bp := zero_lt_one.trans_le hb
  have cp : 0 ≤ cost := by unfold cost listFactor; positivity
  obtain ⟨⟨w',rel⟩,work⟩ := graph_work (A := A) hl pin fixed deep openP size live room safe all
    read p₀ ref cov hb hr pos width (width'.trans fit) (width'.trans span) le path ht z
  have wide : 4*r ≤ 4*listRadius a*r := by
    linarith only [le_mul_of_one_le_left (zero_le_one.trans hr) hb]
  have wall := local_wall_estimate p₀ wide safe hk lip ref.base ref.margin.beta rate.2 big
    k X z.2 Z w' rel
  obtain ⟨F',fn,moment,estimate⟩ := pay U H reg norm hn l mem ref.margin hb p₀ hr hk safe
    lip X (X-Y) Z (sub_sub_cancel _ _)
  rw [sub_sub_cancel] at estimate
  have cut := cut_bound (j := j) (M := M) ap (Eq.refl K) α F' Xw Yw estimate wall
  let dx := G.outerValues a U R r n k I D f E z.1
  let dy := p₀.remainderForce a U l m k r z.2
  let H' := fun i => A*2048^2*(16*P+cost*F' i+64*90720*(Xw i+Yw i))
  have nn (i) : 0 ≤ Xw i := Mod.localRows_nn ..
  have nn' (i) : 0 ≤ Yw i := Mod.mult_nn ..
  have nonneg (i) : 0 ≤ H' i := by
    have := fn i
    have := nn i
    have := nn' i
    unfold H'
    positivity
  refine ⟨⟨A*J Q Q,A*(J Y (p₀.testField ζ Z) +
    (p₀.wallWork a m k r ζ Z (Mod.pack L X) - p₀.wallWork a m k r ζ Z z.2)),
    H',fun i => A*(dx i - dy i),work,?_,nonneg,cut,?_,?_⟩⟩
  · exact layer_coercive hm le half inc p₀ one f V W z ha ac ht
      (lo U H reg norm l mem r hr L p₀.pos X (X-Y) Q)
  · exact wall_charge ap (by positivity : 0 ≤ 16*P) cp (by unfold listBill; positivity :
      0 ≤ listBill (listRadius a)) F' Xw Yw fn nn nn' moment
  · have bn := weight_pos (Nat.cast_pos.mpr mp : (0:ℝ) < M) mass
    refine (div_le_div_of_nonneg_right (far_norm (A := A) dx dy) bn.le).trans ?_
    rw [add_div]
    exact add_le_add (ub _) (vb _)

end Orient.Vib.Pinned.Net

import Order.CoerciveTest
import Order.SmoothCharge
import Order.ForcePrices
import Order.WallEstimate
import Order.TestIdentity
import Order.FrameChart

/-! Agreement on a single enlargement of the observation square.
The coefficients of the localized inequalities may depend on both
samples; their integrable bounds depend on the marginals separately. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

set_option maxHeartbeats 2000000 in
theorem match_tori (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ B₀ > 0, ∀ᶠ a in table w, ∀ B ≥ B₀, ∀ U H, Regular a.η H U →
      PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget → ∀ x ∈ interval a.w,
      ∀ {M L C t}, Mod.Valid a U x c C L → Mod.Valid a U x c C M →
      0 < M → M ≤ L → startMass M ≤ t → 0 < t → ∀ top n, 8*2^top ≤ M →
      ∀ {D S : Finset Lattice}, D.card ≤ M^2 → S ⊆ D → ∀ (p : Frame D L) (q : Frame D M),
      ∀ j : ℕ, ∀ r : ℝ, 1 ≤ listRadius a → 1 ≤ r → 8*listRadius a*r ≤ M →
      (M:ℝ) ≤ (16384*listRadius a)*2^j*r → ∀ ζ, (∀ v ∈ S, ζ v = 1) →
      Protected D (4*listRadius a*r) ζ → (∀ v w, |ζ v-ζ w| ≤ (2048*2^j/M)*distance v w) →
      let m := √(2*t)
      let b := weight M m
      let μ := Mod.measure (regularBase a U top x n (M := L)) t
      let ν := Mod.measure (regularBase a U top x n (M := M)) t
      ∃ A > 0, ∃ f g v w', Budget μ f (B*M^2) ∧ Budget ν g (B*M^2) ∧
        Budget μ v (B*64^j*decay M (Cpl.factor M m)) ∧
        Budget ν w' (B*64^j*decay M (Cpl.factor M m)) ∧
        ∀ z : Sample (Mod.dim L) (Mod.dim M),
          let T := difference p q z
          Nonempty (Cpl.Match A m b (4^j/M^2)
            (Swap.Str.gradient S T + b*Swap.Str.mass₂ S T) (f z.1 + g z.2) (v z.1 + w' z.2)
            (cutoff D ζ) (components D T)
            (fun i => p.readForce a U x t top n z.1 i - q.readForce a U x t top n z.2 i)) := by
  obtain ⟨P,hP,charge⟩ := smooth_charge w
  obtain ⟨d,hd,lower⟩ := Mod.short_form_lower w
  let A := max 2 (6/d)
  have ha : 2 ≤ A := le_max_left _ _
  have ac := (div_le_iff₀ hd).mp (show 6/d ≤ A from le_max_right _ _)
  have ap : 0 < A := by linarith
  obtain ⟨B₀,h₀,bills⟩ := force_prices w hc ap hP
  refine ⟨B₀,h₀,?_⟩
  filter_upwards [charge,lower,bills,Mod.wall_rates w hc] with a pay lo bill rate
  intro B hB U H reg norm hd' x hx M L C t left right hm le ht pt top n big
    D S card inc p q j r hb hr size gap ζ one safe lip m b μ ν
  obtain ⟨fp,v,vp,vb⟩ := bill B hB U H reg norm hd' x hx left hm pt top n (big.trans le) card p j r hr gap
  obtain ⟨gp,u,up,ub⟩ := bill B hB U H reg norm hd' x hx right hm pt top n big card q j r hr gap
  refine ⟨A,ap,_,_,v,u,fp,gp,vp,up,?_⟩
  intro z T
  let X := (Mod.pack L).symm z.1
  let W := p.extend T
  let Y := X-W
  let Z := p.lift ζ • W
  let J := Mod.shortForm a U x r X Y
  let K : ℝ := 2048*2^j/M
  let α := components D T
  let G := p.multipliers a top n z.1
  let I := q.multipliers a top n z.2
  let l := listFactor (listRadius a)
  have hk : 0 < K := by unfold K; positivity
  have bp := zero_lt_one.trans_le hb
  have hp : 0 ≤ l := by unfold l listFactor; positivity
  have work := work_identity (A := A) p q left right le hb hr size pt safe top n z
  have room : 4*r ≤ 4*listRadius a*r := by
    linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hr)]
  have wall := wall_estimate p q room
    safe hk lip left.base left.margin.beta rate.2 (big.trans le) n z
  obtain ⟨F,fpos,moment,estimate⟩ := pay U H reg norm hd' x hx left.margin hb p hr hk safe
    lip X Y T (sub_sub_cancel _ _)
  rw [show X-Y = W from sub_sub_cancel _ _] at estimate
  have cut := cut_bound (j := j) (M := M) ap (Eq.refl K) α F G I estimate wall
  let V := p.remainderForce a U x top n r z.1
  let V' := q.remainderForce a U x top n r z.2
  let h := fun i => A*2048^2*(16*P+l*F i+64*90720*(G i+I i))
  have nn (i) : 0 ≤ G i := Mod.mult_nn _ _ _ _ _ _
  have nn' (i) : 0 ≤ I i := Mod.mult_nn _ _ _ _ _ _
  have pos (i) : 0 ≤ h i := by
    have := fpos i
    have := nn i
    have := nn' i
    unfold h
    positivity
  refine ⟨⟨A*J Z Z,A*(J W (p.testField ζ T) +
      (p.wallWork a top n r ζ T z.1 - q.wallWork a top n r ζ T z.2)),
    h,fun i => A*(V i - V' i),work,?_,pos,cut,?_,?_⟩⟩
  · exact coercive_test p inc one T ha ac hm ht pt (lo U H reg norm x hx r hr L p.pos X Y Z)
  · exact wall_charge ap (by positivity : 0 ≤ 16*P) hp (by unfold listBill; positivity :
      0 ≤ listBill (listRadius a)) F G I fpos nn nn' moment
  · have bn : 0 < b := weight_pos (Nat.cast_pos.mpr hm) _
    refine (div_le_div_of_nonneg_right (far_norm (A := A) V V') bn.le).trans ?_
    rw [add_div]
    exact add_le_add (vb _) (ub _)

end Orient.Vib.Block

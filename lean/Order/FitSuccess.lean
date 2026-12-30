import Order.ChannelFit
import Order.LightBand

/-! A lifted patch that passes the fit and displacement tests gives
one term of weight one in the actual preliminary channel sum. -/
noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem fit_success : Uniform D fun r B => ∀ j, r.Input j → ∀ p X, r.admissible j p X →
    ∀ N, Hierarchy p (step r j) (active r j p X) N →
    ∀ i < j, ∀ c ∈ clean r j p X N i,
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q →
    ∀ x Y, r.admissible j p Y → B.encode γ j p Y = {b with lift := x} →
    x ∉ wallHit r j p b i c →
    ∀ z, sepDist p c z < discRadius r.a i →
    ∀ P, ringPatch r j p X i c P → Set.InjOn P ↑(extend (patch (r.a.R i) true)) →
    fitTest r i p c z (cutSource r.a i p b x P) → 1 ≤ r.prelim i p z Y := by
  intro w
  filter_upwards [large_R w,scales_deep w,reserve w,lemma42 w,Vib.free_uniform w,
    Fibre.interior Rigid.charts w,exit_tuning w,edge_tuning w,position_tuning w,Swap.Str.strip_uniform w]
    with a hr scale res code fe int tune edge pos strips
  intro num v cold U hu j inp p X hx N net i hij c hc γ b Q onP x Y hy dst pass z close P h inj fit
  let r := run a U
  let W := cutSource a i p b x P
  have sp := (fe num v cold U hu j inp).2
  have enc := code num v cold U hu j sp
  have R : Fibre.Ready r j := ⟨v,sp,int,rfl,rfl⟩
  have le : a.cz ≤ r.spacing j := tune.2.1 _ (sp.1 j le_rfl).1
  obtain ⟨small,dist⟩ := pos _ (sp.1 i hij.le).1
  obtain ⟨cap,A,sub,mem⟩ := fitted_labels (r := r) (B := book a U)
    R hr hx hy net hc hij (scale i) enc rfl res.low res.high rfl dst onP tune.1 le
    (edge.2.2 i) small (dist i) h inj pass close fit
  have meshPos (k) (hk : k ∈ Icc 1 (12*Nat.clog 2 (a.R i))) : 0 < mesh a (a.R i) k := by
    obtain ⟨k0,k1⟩ := mem_Icc.mp hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (strips num i n k1 true).1
  obtain ⟨center,polar,disp,avg⟩ := fit
  exact old_patch (W := W) (F := outsideLabels a i p W) (b := b) (P := P)
    R hr hx hy net hc hij (scale i) enc res.low res.high rfl dst onP tune.1 le edge.1 edge.2.1
    (edge.2.2 i) h pass close sub (fun _ hv => cut_agree _ hv) mem cap
    center polar disp (fun k hk => ⟨meshPos k hk,avg k hk⟩)

end Orient.Rec

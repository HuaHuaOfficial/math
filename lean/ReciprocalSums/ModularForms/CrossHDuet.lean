import ReciprocalSums.DescentConditions.CrossDSlice
import ReciprocalSums.DescentConditions.CrossDWeave
import ReciprocalSums.LocalEstimates.Tables

/-! Finite character comparison after the dyadic key is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.AxisPair
open ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.EllipticCurves.Horizontal IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "k₂" => ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h N:ℕ} {Z:Points (m:K₂)→+K₂}
    {ζ:A₂} {α:I N→Tate.U N} {γ:I N→G₂}
    {B:Type} [AddCommGroup B] [Fintype B]
    {f:G₂} {c:Oˣ} {v:ℕ→L}

open CM.AxisPair.Solving ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Derivative
open CM.Dyadic ReciprocalSums.EllipticCurves.Good ReciprocalSums.QuadraticOrders
variable {J A M:Type} [AddCommGroup A] [AddCommGroup M]
  {b K:ℕ} {ε:ℚ} {χ:Quad ℚ} {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
  {hs:Splits χ} {b₀:GI} {ξ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}


variable {r:ℕ}
open ReciprocalSums.CrossDyad.Node (Depth node_marked_frame node_thin_power)
variable {g₀:ℕ}

theorem node_exact_measuring
    (sm:Depth (m:K₂) g₀)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit b}
    (ht:∀σ∈inertia,branchMap hs b₀ ψ σ=1)
    {Y:I (n+1)×I b→Geom (m:k₂)}
    (hY:Shift (branchMap hs b₀ (Angle.both (n+1) ξ ψ)) Y) :
    ∃x:I (n+1)×I b→O,
      Rebuilt m Z (filtered m Y) g ζ (inertiaAddress c (n+1) b) f (v b) b
        ((branchMap hs b₀ (Angle.both (n+1) ξ ψ)) f).toAdd x:=by
  let d:=((branchMap hs b₀ (Angle.both (n+1) ξ ψ)) f).toAdd
  have H:=node_marked_frame hs b₀ he hb hζ sm hY ht
  obtain ⟨x,hx,_⟩:=measured_shell mu hζ hZ H hf hfix (exposed hh d)
    (shifted_frame hY f) (hv.2 b).1 (inertiaAddress c (n+1) b)
    (marked_translate hs b₀ he hb hζ mu hY ht)
  exact ⟨x,hx⟩

theorem node_measured_charge
    (sm:Depth (m:K₂) g₀)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit h} (e:b≤h)
    {p:G₂→*Multiplicative (I b)} (hp:project (shrink e) (branchMap hs b₀ ψ)=p)
    (ht:∀σ∈inertia,p σ=1)
    {Q:I (n+1)×I b→Geom (m:k₂)} {x:I (n+1)×I b→O}
    {V:I (n+1)×I h→Geom (m:k₂)}
    (hq:Rebuilt m Z Q g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd x)
    (hd:LocalDiff r (Tr (keep (n+1) e) _ (filtered m V)) Q
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    :
    let d:=((branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))) f).toAdd
    ∃z:I (n+1)×I b→O,∀(θ:Pulse.Test (n+1)) (η:Pulse.Test b), θ.IsPrimitive →
      gateValue hζ c f v d θ η * ((shroud n:K₂)*facet x θ η+(2:K₂)^r*facet z θ η) =
        (shroud n:K₂)^2*listen m Z (Pulse.duplex θ η) (Tr (keep (n+1) e) _ V):=by
  intro d
  let t':=branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))
  have ht':t'=combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p:=by
    unfold t'
    rw [Pulse.branch_join,squeezed,hp]
  have htq:∀σ∈inertia,branchMap hs b₀ (squeeze e ψ) σ=1:=by
    rw [squeezed,hp];exact ht
  obtain ⟨R,hR,hR'⟩:=hd
  have hS:Shift t' R:=by
    rw [ht']
    intro σ i
    simpa only [add_sub_cancel_right] using hR' σ
      (i+(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd)
  have h₂:(2:ℕ)^r • R=filtered m (Tr (keep (n+1) e) _ V)-Q:=by
    rw [←tr_filtered];exact funext hR
  obtain ⟨z,hz⟩:=node_exact_measuring sm he hb hζ mu hf hfix hv hZ hh htq hS
  rw [←ht'] at hq
  refine ⟨z,fun θ η hθ=>?_⟩
  exact charge_eq hθ Z (hq.listens mu hζ θ η) (hz.listens mu hζ θ η) h₂

theorem node_duet
    (sm:Depth (m:K₂) g₀)
    (he:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(ξ i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (mu:High.Mark ζ u g)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v)
    (hZ:NormalLog (m:=m) Z)
    (hh:n+1≤b) {ψ:cutGroup χ→*Digit h} (e:b≤h)
    {p:G₂→*Multiplicative (I b)} (hp:project (shrink e) (branchMap hs b₀ ψ)=p)
    (ht:∀σ∈inertia,p σ=1)
    {Q:I (n+1)×I b→Geom (m:k₂)} {x:I (n+1)×I b→O}
    {r:ℕ} {V H:I (n+1)×I h→Geom (m:k₂)}
    (hq:Rebuilt m Z Q g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd x)
    (hd:LocalDiff r (Tr (keep (n+1) e) _ (filtered m V)) Q
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    {Q':I (n+1)×I b→Geom (m:k₂)} {y:I (n+1)×I b→O}
    (hq':Rebuilt m Z Q' g ζ (inertiaAddress c (n+1) b) f (v b) b
      ((combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p) f).toAdd y)
    (hd':LocalDiff r (Tr (keep (n+1) e) _ (filtered m H)) Q'
      (fun σ=>(combine (branchMap hs b₀ ((shave (n+1)).comp ξ)) p σ).toAdd))
    {l:List J} {a:J→Numerator} {w:J→I (n+1)×I h}
    (hL:V=eraseAt l a w ((2:ℤ) • H)) :
    Duet n r b l a (keep (n+1) e ∘ w) x y:=by
  obtain ⟨z,hz⟩:=node_measured_charge sm he hb hζ mu hf hfix hv hZ hh e hp ht hq hd
  obtain ⟨z',hz'⟩:=node_measured_charge sm he hb hζ mu hf hfix hv hZ hh e hp ht hq' hd'
  have h₁:=congrArg (Tr (keep (n+1) e) _) hL
  rw [tr_erase,map_zsmul] at h₁
  refine ⟨z,z',fun θ η hθ=>?_⟩
  let d:=((branchMap hs b₀ (Angle.both (n+1) ξ (squeeze e ψ))) f).toAdd
  apply mul_left_cancel₀ (gate_ne hζ c hv d hh hθ η)
  have hl:=hz θ η hθ
  have hr:=hz' θ η hθ
  rw [h₁,listen_erase,map_zsmul,zsmul_eq_mul,Int.cast_ofNat] at hl
  rw [hl,mul_left_comm (gateValue hζ c f v d θ η) (_*2),hr]
  ring

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
open Solving
variable {J₀:Type} {sm:Sample K ε m} {c₀':Oˣ}
variable {ζ:A₂} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}
    {f:G₂} {v':ℕ→Unram.L} {c' : Oˣ} {M:Model}
open ReciprocalSums.CrossDyad.Node (Depth node_marked_frame node_thin_power)
variable {j₀:ℕ}

theorem node_row_recovered
    (sm:Depth (m:K₂) j₀)
    {r₁:ℕ} {ψ:cutGroup χ→*Digit r₁}
    (hd:Dialed χ b₀ θ u c')
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z) (hh:n+1≤r₁)
    (ht:∀σ∈inertia,branchMap hs b₀ ψ σ=1)
    {Y:I (n+1)×I r₁→Geom (m:k₂)}
    (hy:Shift (branchMap hs b₀
      (Angle.both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ) ψ)) Y) :
    ∃x:I (n+1)×I r₁→O,
      Recovered m n r₁ Z Y (combine (branchMap hs b₀
        ((shave (n+1)).comp ((ReciprocalSums.OnePlace.scale u.val).comp θ)))
        (branchMap hs b₀ ψ)) γ ζ c' f v' x := by
  obtain ⟨k,hk,hπ,ρ,he,hb⟩:=hd
  have hi:∀j,thin m (framed m Y j):=(node_marked_frame hs b₀ he hb hζ sm hy ht).1
  obtain ⟨x,hx⟩:=node_exact_measuring sm he hb hζ mu hf hfix hv hZ hh ht hy
  obtain ⟨h₁,h₂⟩:=node_thin_power sm (shifted_frame hy) hi (n+1)
  rw [branch_join] at h₁ hx
  exact ⟨x,h₁,h₂,hx⟩

theorem DeepReads.node_identify
    (sm:Depth (m:K₂) j₀)
    {B B':∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)}
    {P P':I (n+1)→Tape} {l:List J₀} {a:J₀→Numerator} {g:J₀→cutGroup χ}
    (hd:Dialed χ b₀ θ u c')
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:NormalLog (m:=m) Z)
    (hL:∀ᶠ i in U₀,B i=eraseAt l a (trimAt u θ (η i) n ∘ g) ((2:ℤ) • B' i))
    (h₂:(2:O)∈maximalIdeal O) :
    let t:=branchMap hs b₀ ((shave (n+1)).comp ((ReciprocalSums.OnePlace.scale u.val).comp θ))
    let p:=fun i=>branchMap hs b₀ (η i)
    DeepReads m n f v' Z γ ζ c' (fun i=>height (r₀ i)) U₀ t p B P u →
    DeepReads m n f v' Z γ ζ c' (fun i=>height (r₀ i)) U₀ t p B' P' u →
    live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P)=
      live h₂ n (cascade l a (toothLimit ∘ oldTooth θ η U₀ n ∘ g))*2*
      live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P') := by
  intro t p' hR hR'
  obtain ⟨k,hk,hπ,ρ,he,hb⟩:=hd
  refine common_credit h₂ l a (oldTooth θ η U₀ n ∘ g) ?_
  intro b hu Φ E
  obtain ⟨p₁,x,Q,_,ht,hx,_,_,hq,hD⟩:=hR b hu
  obtain ⟨p₂,y,Q',_,ht',hy,_,_,hq',hD'⟩:=hR' b hu
  have hw:=trimAt_words u θ η U₀ n b g l
  obtain ⟨i,⟨⟨hi,hi'⟩,hwide⟩,hline⟩:=((((hD b).and (hD' b)).and hw).and hL).exists
  obtain ⟨e,hp₁,hh⟩:=hi
  obtain ⟨e',hp₂,hh'⟩:=hi'
  have hpp:p₁=p₂:=hp₁.symm.trans hp₂
  rw [←hpp] at hq' hh'
  have hu':=node_duet sm he hb hζ mu hf hfix hv hZ hu e hp₁ ht hq hh hq' hh' hline
  have hE:cascade l a (tooth ∘ ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u ∘ keep (n+1) e ∘ trimAt u θ (η i) n ∘ g) =
      cascade l a (fun j:J₀=>tooth ((oldTooth θ η U₀ n (g j)).1,red b (oldTooth θ η U₀ n (g j)).2)):=by
    unfold cascade
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    exact congrArg ((a j).eval ∘ tooth) (hwide j hj e)
  unfold Φ E
  have hfinal:=hu'.envelope h₂ hx hy
  dsimp only [Function.comp] at hfinal hE
  rw [hE] at hfinal
  exact hfinal
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

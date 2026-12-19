import ReciprocalSums.DescentCohomology.CTCrank
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import ReciprocalSums.DescentCohomology.CTBanks
import ReciprocalSums.DescentCohomology.CTPrism
import ReciprocalSums.DescentCohomology.CTDeluge
import ReciprocalSums.WeilPairing.Opposite
import ReciprocalSums.WeilPairing.GoodWall
import ReciprocalSums.Descent.QuadraticPairs.Sail

/-! The part of CTDrum, CTPeel, CTPayList, CTQuill, CTOrchard needed for the original Sail. No assumption of a second primitive-level modular form. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology

def highPass:Ultrafilter ℕ:=Ultrafilter.of (atTop:Filter ℕ)

theorem highTarget:Tendsto (fun i:ℕ=>i) highPass atTop:=
  tendsto_id.mono_left (Ultrafilter.of_le atTop)

abbrev stride (s:O) : Tape := binomialSeries O s

theorem cross_stride {ι:Type} {f:Filter ι} {x:ι→O} {s:O} (h:Tendsto x f (𝓝 s)) :
    Tendsto (fun i=>stride (x i)) f (𝓝 (stride s)):=by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simpa only [stride,binomialSeries_coeff,smul_eq_mul,mul_one,Function.comp_def] using
    ((PadicInt.continuous_choose (p:=2) n).tendsto s).comp h

theorem stride_limit (s:O) :
    Tendsto (fun b=>(1+PowerSeries.X:Tape)^(Dyadic.red b s).val) highPass (𝓝 (stride s)) := by
  have h:Tendsto (fun i:ℕ=>((Dyadic.red i s).val:O)) highPass (𝓝 s):=by
    apply ReciprocalSums.DescentCohomology.Turn.padic
    intro b
    filter_upwards [highTarget.eventually (eventually_ge_atTop b)] with i hi
    rw [map_natCast]
    exact (ZMod.cast_eq_val _).symm.trans (PadicInt.cast_toZModPow (p:=2) b i hi s)
  simpa only [stride,binomialSeries_nat] using cross_stride h

theorem stride_at (s:O) (b:ℕ) :
    wrap b ∣ stride s-(1+PowerSeries.X:Tape)^(Dyadic.red b s).val:=by
  let a:=fun i=>(1+PowerSeries.X:Tape)^(Dyadic.red i s).val
  have he (i:ℕ): ∃q:Tape,b ≤ i→a i-a b=wrap b*q:=by
    by_cases hi:b ≤ i
    · have H:wrap b∣a i-a b:=by
        have he:((Dyadic.red i s).val:I b)=Dyadic.red b s:=
          (ZMod.cast_eq_val _).symm.trans (PadicInt.cast_toZModPow (p:=2) b i hi s)
        rw [←reduce_iff]
        unfold a
        rw [map_pow,map_pow,←he]
        exact (representative (repeat_power («O»:=O) b) (Dyadic.red i s).val).symm
      obtain ⟨q,hq⟩:=H
      exact ⟨q,fun _=>hq⟩
    exact ⟨0,fun h=>False.elim (hi h)⟩
  choose q hq using he
  obtain ⟨Q,hQ⟩:=tape_limit highPass q
  have h:Tendsto (fun i=>a i-a b) highPass (𝓝 (wrap b*Q)):=by
    apply ((tendsto_const_nhds (x:=(wrap b:Tape))).mul hQ).congr'
    filter_upwards [highTarget.eventually (eventually_ge_atTop b)] with i hi
    exact (hq i hi).symm
  exact ⟨Q,tendsto_nhds_unique ((stride_limit s).sub (tendsto_const_nhds (x:=a b))) h⟩
def toothLimit {N:ℕ} (w:I N×O) : Sheet O :=
  C (stride w.2)*(1+PowerSeries.X:Sheet O)^w.1.val

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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

variable {χ:Quad ℚ} {h n:ℕ} {S:Finset ℕ} {f₀ g₀':ℕ→cutGroup χ}
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.FixedOdd
open scoped Pointwise

def tameFigure {H:ℕ→ℕ} (U₀:Ultrafilter ℕ) (g:∀i,Digit (H i)) : O :=
  (U₀.map (fun i:ℕ=>((g i).toAdd.val:O))).lim

theorem tameFigure_limit {H:ℕ→ℕ} (U₀:Ultrafilter ℕ) (g:∀i,Digit (H i)) :
    Tendsto (fun i:ℕ=>((g i).toAdd.val:O)) U₀ (𝓝 (tameFigure U₀ g)):=
  (U₀.map (fun i:ℕ=>((g i).toAdd.val:O))).le_nhds_lim

theorem tameFigure_finite {H:ℕ→ℕ} (U₀:Ultrafilter ℕ) (g:∀i,Digit (H i)) (b:ℕ) :
    ∀ᶠ i in U₀,∀e:b≤H i,Solving.shrink e (g i).toAdd=red b (tameFigure U₀ g):=by
  have hv:Tendsto (fun i:ℕ=>Multiplicative.ofAdd ((g i).toAdd.val:O))
      U₀ (𝓝 (Multiplicative.ofAdd (tameFigure U₀ g))):=tameFigure_limit U₀ g
  have hy:=((shave_cont b).tendsto _).comp hv
  have hz:=hy.eventually
    ((isOpen_discrete {shave b (Multiplicative.ofAdd (tameFigure U₀ g))}).mem_nhds (Set.mem_singleton _))
  filter_upwards [hz] with i hi e
  have ht:red b ((g i).toAdd.val:O)=red b (tameFigure U₀ g):=
    congrArg Multiplicative.toAdd (show shave b (Multiplicative.ofAdd ((g i).toAdd.val:O))=
      shave b (Multiplicative.ofAdd (tameFigure U₀ g)) from hi)
  rw [map_natCast] at ht
  exact (ZMod.cast_eq_val _).trans ht

def oldTooth (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (n:ℕ) (g:cutGroup χ) : I (n+1)×O :=
  (red (n+1) (θ g).toAdd,tameFigure U₀ (fun i=>η i g))

def trimAt (u:Oˣ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (ψ:cutGroup χ→*Digit h) (n:ℕ) (g:cutGroup χ) : I (n+1)×I h :=
  (both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ) ψ g).toAdd

theorem trimAt_limit (u:Oˣ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (n b:ℕ) (g:cutGroup χ) :
    ∀ᶠ i in U₀,∀e:b≤H i,
       ReciprocalSums.DescentCohomology.Ink.relabel (n+1) b u (keep (n+1) e (trimAt u θ (η i) n g))=
        ((oldTooth θ η U₀ n g).1,red b (oldTooth θ η U₀ n g).2):=by
  filter_upwards [tameFigure_finite U₀ (fun i=>η i g) b] with i hi e
  apply Prod.ext
  · change red (n+1) (↑u⁻¹:O)*red (n+1) (u.val*(θ g).toAdd)=red (n+1) (θ g).toAdd
    rw [←map_mul,←mul_assoc,Units.inv_mul,one_mul]
  exact hi e

def FixedFrob (q:ℕ) [Fact q.Prime] (v:Γ ℚ_[q]) : Prop :=
  ∀{a:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl q},ReciprocalSums.WeilPairing.FixedOdd.Branch q a Q i→
    ∀x:ZI,Ideal.Quotient.mk Q (atVertex q a v • x)=Ideal.Quotient.mk Q x ^q

def Labelled (χ:Quad ℚ) (S:Finset ℕ) (f g:ℕ→cutGroup χ) : Prop :=
  ∃c:GI,c∉cutGroup χ ∧ ∀l∈S,∀[Fact l.Prime],∃(v:Γ ℚ_[l]) (a:GI),
    FixedFrob l v ∧ (f l).val=atVertex l a v ∧ (g l).val=atVertex l (c*a) v

def tameLedger (m:ℚ) (S:Finset ℕ) [∀l:S,Fact l.val.Prime]
    (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (f:ℕ→cutGroup χ) : Fiber O n :=
  ∏l:S,live h₂ n (localEuler m l.val (toothLimit (oldTooth θ η U₀ n (f l.val))))

theorem Labelled.square [∀l:S,Fact l.val.Prime] (hr:Labelled χ S f₀ g₀') :
    ∃(c:GI) (x:S→GI) (v:∀l:S,Γ ℚ_[l.val]),
      c∉cutGroup χ ∧ (∀l:S,FixedFrob l.val (v l)) ∧
      ∀(l:S) (t:Bool), (if t then g₀' l.val else f₀ l.val).val=
        atVertex l.val (if t then c*x l else x l) (v l):=by
  obtain ⟨c,hc,h⟩:=hr
  have hu:∀l:S,∃(v:Γ ℚ_[l.val])(a:GI),FixedFrob l.val v ∧
      (f₀ l.val).val=atVertex l.val a v ∧ (g₀' l.val).val=atVertex l.val (c*a) v:=
    fun l=>h l.val l.property
  choose v a ha hb hd using hu
  exact ⟨c,a,v,hc,ha,fun l t=>by cases t;exact hb l;exact hd l⟩

def Charged (m:ℚ) (S:Finset ℕ) (θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    {H:ℕ→ℕ} (η:∀i,cutGroup χ→*Digit (H i)) (U₀:Ultrafilter ℕ)
    (f g:ℕ→cutGroup χ) (n:ℕ) (P W:I (n+1)→Tape) : Prop :=
  ∀[∀l:S,Fact l.val.Prime],∀h₂:(2:O)∈maximalIdeal O,
    Associated (tameLedger m S θ η U₀ h₂ n f * live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp W))
      (live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P)) ∧
    Associated (tameLedger m S θ η U₀ h₂ n g * live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow W)))
      (live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P)))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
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
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}

theorem Sail.re_meter
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (hn:0<n) (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i))
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:NormalLog (m:=m) Z) (hm:(m:k₂)≠0) (hl:(m:k₂)≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (rev:Bool) :
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p:=fun i=>branchMap hs b₀ (η i)
  ∃(B:∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)) (ζ:A₂)
    (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,
      Marks L₀ hm hl (dial L₀ hj) (L₀.unbeam u j (height (r₀ i))) (B i ∘ way rev _)
        ((way rev _) ∘ coords t (p i)) e C₀ γ ζ f (v' (height (r₀ i))) Z
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (Physical.entry rev P₀)))):=by
  intro b t p'
  obtain ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp ht
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
  have hp':∀ᶠ i in U₀,IsLocallyConstant (p' i) ∧ (∀σ∈inertia,p' i σ=1):=by
    filter_upwards [hfed,hr] with i hi hi'
    exact hi.clock hi'
  exact ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.meter L₀ hj φ hφ hm hl rev sm he' mark hn hζ hf hfix hv hZ hh hp' hd⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

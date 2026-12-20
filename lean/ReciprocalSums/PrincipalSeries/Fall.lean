import ReciprocalSums.PrincipalSeries.Steady

/-! Exact finite descent of the normalized row.  No chosen lifts have
to be additive, or agree as the precision is increased. At every finite
precision the *whole* row, not just its value at finitely many group
elements, agrees with a row at the lower thickness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Movement
local notation "O" => ℤ_[2]
variable {n k r:ℕ} {p:ArithmeticFiber n} (L:Lens p)

def fall (hr:r≤k) : L.space k →+* L.space r :=
  Ideal.Quotient.lift (Ideal.span {L.raised k}) (AdjoinRoot.mk (L.raised r))
    (fun f hf => AdjoinRoot.mk_eq_zero.mpr
      ((pow_dvd_pow L.test hr).trans (Ideal.mem_span_singleton.mp hf)))

theorem fall_surj (hr:r≤k) : Function.Surjective (L.fall hr) := by
  intro a
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨AdjoinRoot.mk _ f,rfl⟩

theorem fall_ker (hr:r≤k) (a:L.space k) :
    L.fall hr a=0 ↔ AdjoinRoot.mk (L.raised k) L.test^r ∣ a := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective a
  let W:=AdjoinRoot.mk (L.raised k)
  change AdjoinRoot.mk (L.raised r) f=0 ↔ W L.test^r ∣ W f
  constructor
  · intro h
    rw [←map_pow]
    exact map_dvd W (AdjoinRoot.mk_eq_zero.mp h)
  · rintro ⟨v,hv⟩
    have h:=congrArg (L.fall hr) hv
    rw [map_mul,map_pow] at h
    change AdjoinRoot.mk (L.raised r) f =
      AdjoinRoot.mk (L.raised r) L.test ^ r * L.fall hr v at h
    have hz : AdjoinRoot.mk (L.raised r) (L.test^r) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (dvd_refl (L.raised r))
    rw [h,←map_pow,hz,zero_mul]

theorem fall_unbeam (hr:r≤k) (u:Oˣ) (h:ℕ) (x:Address n h) :
    L.fall hr (L.unbeam u k h x) = L.unbeam u r h x := by
  unfold unbeam phaseI
  rw [map_mul,map_pow,map_add,map_one]
  rfl

end ReciprocalSums.DescentCohomology.Pass.Lens

namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {I J R W:Type} [Fintype J] [CommRing R] [Algebra O R]
  [CommRing W] {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
  {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
  {g:I→cutGroup χ→R→+Geom m} {b e:ℕ}

structure FiniteLine (b:ℕ) (T:cutGroup χ→W) (z:cutGroup χ→W→+Geom m) : Prop where
  near : ∀t,Loc (fun x=>z x t)
  cap : ∀x t,(2:ℕ)^b • z x t=0
  law : ∀x y t,z (x*y) t = z x t + move m x (z y (T x*t))

def fixedRow (b e:ℕ) (δ:O) (w:R→+Geom m)
    (T:cutGroup χ→R) (z:cutGroup χ→R→+Geom m) (x:cutGroup χ) : R→+Geom m :=
  (2:ℕ)^(e-b) • ((z x).comp (AddMonoidHom.mulLeft (algebraMap O R δ))) -
  ((move m x).comp (w.comp (AddMonoidHom.mulLeft (T x))) - w)

theorem fixedRow_value (b e:ℕ) (δ:O) (w:R→+Geom m)
    (T:cutGroup χ→R) (z:cutGroup χ→R→+Geom m) (x:cutGroup χ) (t:R) :
    fixedRow b e δ w T z x t =
      (2:ℕ)^(e-b) • z x (δ • t) - (move m x (w (T x*t)) - w t) := by
  rw [Algebra.smul_def]
  rfl

theorem FiniteLine.correct {T:cutGroup χ→R} {z:cutGroup χ→R→+Geom m}
    (hz:FiniteLine e T z) (hT:Loc T)
    (ht:∀x y,(2:R)^b ∣ T (x*y)-T x*T y)
    (hb:b≤e) (δ:O) (w:R→+Geom m) (hc:∀t,(2:ℕ)^b • w t=0) :
    FiniteLine b T (fixedRow b e δ w T z) := by
  constructor
  · intro t x
    have ha:∀ᶠ y:cutGroup χ in 𝓝 x,move m y (w (T x*t))=move m x (w (T x*t)) :=
      (ReciprocalSums.WeilPairing.Clock.loc_act (w (T x*t))).pre continuous_subtype_val x
    filter_upwards [hz.near (δ • t) x,hT x,ha] with y hy hj hs
    rw [fixedRow_value,fixedRow_value,hj,hs,hy]
  · intro x t
    rw [fixedRow_value,smul_sub,←mul_smul,←pow_add,Nat.add_sub_of_le hb,hz.cap,
      smul_sub,←map_nsmul,hc,hc,map_zero,sub_zero,sub_zero]
  · intro x y t
    have ha:w (T (x*y)*t)=w (T y*(T x*t)) := by
      apply vanish_difference w hc
      rw [←mul_assoc,mul_comm (T y),←sub_mul]
      exact dvd_mul_of_dvd_left (ht _ _) _
    simp only [fixedRow_value,hz.law,smul_add,ha,move_mul,map_sub,map_nsmul,
      mul_smul_comm]
    abel
theorem FiniteLine.descend {T:cutGroup χ→R} {z:cutGroup χ→R→+Geom m}
    (hz:FiniteLine b T z) (P:R→+*W) (hs:Function.Surjective P)
    (hk:∀x t,P t=0 → z x t=0) :
    ∃v:cutGroup χ→W→+Geom m, FiniteLine b (P ∘ T) v ∧ ∀x t,v x (P t)=z x t := by
  have hsur:=hs
  choose f hf using hsur
  have he (x:cutGroup χ) (t:R) : z x (f (P t))=z x t := by
    rw [←sub_eq_zero,←map_sub]
    exact hk _ _ (by rw [map_sub,hf,sub_self])
  let v:cutGroup χ→W→+Geom m := fun x => AddMonoidHom.mk' (fun t => z x (f t)) (by
    intro y t
    obtain ⟨y,rfl⟩:=hs y
    obtain ⟨t,rfl⟩:=hs t
    rw [←map_add,he,he,he,map_add])
  have hv (x:cutGroup χ) (t:R) : v x (P t)=z x t := he x t
  refine ⟨v,⟨fun t=>hz.near (f t),fun x t=>hz.cap x (f t),?_⟩,hv⟩
  intro x y t
  obtain ⟨t,rfl⟩:=hs t
  rw [Function.comp_apply,←map_mul,hv,hv,hv,hz.law]

theorem Tracks.descent (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hL:∀ᶠ i in (u:Filter I),Loc (L i) ∧
      ∀x y,(2:R)^a i ∣ L i (x*y)-L i x*L i y)
    (B:Module.Basis J O R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:R,
      orientAt U u h (register U u a g) (x,c*t)=0) :
    let δ:O:=(TateImage.limit u (overCut U χ) h + 1).det
    let w:R→+V O:=rebate U u h _ (tr.inside ha hl) 1
    ∀b:ℕ,∀ᶠ i in (u:Filter I),∃v:cutGroup χ→W→+Geom m,
      FiniteLine b (P ∘ L i) v ∧ ∀x t,
      v x (P t)=(2:ℕ)^(a i-b) • g i x (δ • t) -
        (move m x (slot U b (w (L i x*t))) - slot U b (w t)) := by
  intro δ w b
  have he:=tr.refund ha hl B id c h hh h₀ b
  filter_upwards [tr.capped,tr.law,tr.near,hL,ha.eventually (eventually_ge_atTop b),he]
    with i hcap hlaw hnear hLl hi hid
  have hbase:FiniteLine (a i) (L i) (g i):=⟨hnear,hcap,hlaw⟩
  let r: R→+Geom m:=(slot U b).comp w
  have hr:=hbase.correct hLl.1
    (fun x y=>(pow_dvd_pow (2:R) hi).trans (hLl.2 x y))
    hi δ r (fun _=>slot_tors U b _)
  have ht (x:cutGroup χ) (t:R) (ht:P t=0) :
      fixedRow b (a i) δ r (L i) (g i) x t=0 := by
    obtain ⟨v,rfl⟩:=(hk t).mp ht
    rw [fixedRow_value,sub_eq_zero,←smul_mul_assoc]
    have h₁:=hid x v
    change (2:ℕ)^(a i-b) • g i x ((δ • c)*v) =
      move m x (slot U b (-offset U u h _ (c*(L i x*v)))) -
      slot U b (-offset U u h _ (c*v)) at h₁
    change _ = move m x (slot U b (-offset U u h _ (1*(L i x*(c*v))))) -
      slot U b (-offset U u h _ (1*(c*v)))
    rw [one_mul,one_mul,mul_left_comm (L i x)]
    exact h₁
  obtain ⟨v,hv,hv'⟩:=hr.descend P hs ht
  refine ⟨v,hv,fun x t=>?_⟩
  rw [hv',fixedRow_value]
  rfl

end ReciprocalSums.DescentCohomology.Shore
end

/-! Keep the actual group table and division choices behind the
integral row. The price for an arbitrary precision of the same
table is available independently of the chosen high lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V]

def Dossier (χ:Quad ℚ) (M:Dial J V) (a:I→V) (b:Γ ℚ→I) (e:ℕ)
    (b₀ b₂:Γ ℚ) (B:I→Geom (m:k₂)) (g:cutGroup χ→V→+Geom m) : Prop :=
  ∃P D:I→Geom m,(∀j,(2:ℕ)^e • D j=P j) ∧
    (∀x∈cutGroup χ,∀j,act m x (P j)=P (j+b x)) ∧ B=branchAt m b₀ ∘ P ∧
    ∀x:cutGroup χ,∀t:V,g x t=∑j,(PadicInt.toZModPow e (M.coeff (t*a j))).val •
      shiftedPair m (-b) (orient m b₂ b₀ D) x.val j

end ReciprocalSums.DescentCohomology.Braid
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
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


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}

theorem Sail.physical_axis
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀, Odd (r₀ i))
    (hdial:Dialed χ b₀ θ u c₀)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)):
    ∀ᶠ i in U₀,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Axis
      (ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n)
      (halfAddress n (height (r₀ i))) ζ := by
  let b := (ReciprocalSums.OnePlace.scale u.val).comp θ
  let t := branchMap hs b₀ ((shave (n+1)).comp b)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hfed,_⟩:=h
  obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp ht
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
  filter_upwards [hfed,hr,hh.eventually (eventually_ge_atTop (n+1))] with i hi hi' hheight
  exact he'.axis (hi.clock hi').1 (hi.clock hi').2 hheight


theorem Sail.solder
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (A:Anchor χ ρ₁) (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g) :
    ∃(B:∀i,Address n (height (r₀ i))→Geom (m:k₂)) (loc:G₂→cutGroup χ),
    (∀σ,A.pull (loc σ).val=resGal F₂ σ) ∧
    (∀e:ℕ,∀ᶠ i in U₀,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (height (r₀ i))) ∧
      (dial L₀ hj).Priced (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>B i (-j)) (L₀.unbeam u j (height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e) ∧
    ∀e:ℕ,∀ᶠ i in U₀,
      let μ := fun x:cutGroup χ => ReciprocalSums.DescentCohomology.Radial.phase (L₀.raised j) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ i)))
        (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ i).comp ρ₁)) (A.pull x.val)
      ∃g:cutGroup χ→L₀.space j→+Geom m,
        (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
        (∀x y t,g (x*y) t=g x t+act m x.val (g y (μ x*t))) ∧
        PricedAt (n+1) e (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) loc μ g ∧
        Dossier χ (dial L₀ hj) (L₀.unbeam u j (height (r₀ i)))
          (roll θ (r₀ i) (η i) u n) e b₀ b₂ (B i) g := by
  let loc:G₂→cutGroup χ := fun σ =>
    ⟨twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ σ,return_inside he hb σ⟩
  let b := (ReciprocalSums.OnePlace.scale u.val).comp θ
  let t := branchMap hs b₀ ((shave (n+1)).comp b)
  obtain ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  have hpriced : ∀e:ℕ,∀ᶠ i in U₀,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (height (r₀ i))) ∧
      (dial L₀ hj).Priced (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>B i (-j)) (L₀.unbeam u j (height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e := by
    intro e
    obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
    have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp hθ.1
    have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
    have hmatch := ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.price_sheet L₀ hj φ hφ
      (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
      true sm he' mark hζ hv hZ hd e
    filter_upwards [hmatch,hh.eventually (L₀.turns hj e)] with i hp hperiod
    exact ⟨⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩,hp⟩
  refine ⟨B,loc,fun σ => hb.at_return A he σ,hpriced,fun e=>?_⟩
  filter_upwards [hfed,hpriced e,hh.eventually (eventually_ge_atTop (n+1)),hψ]
    with i hí hprice hheight hψ'
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hí.actual e
  obtain ⟨hw,hpay⟩:=hprice
  rw [hB] at hpay
  obtain ⟨⟨j₀,he',hη'⟩,hψ''⟩:=hψ'
  obtain ⟨v,_,hv⟩:=signed_to_cut he' hη' hψ''
  have hmv:=roll_motion hθ.1 hv.1 u hheight
  have hanti:=roll_reflects hθ hv u n
  have hg:=cross_gauge he ha hb hF hanti (roll_gauge he ha hbb hs ht' hψ'' u n)
  have hY:=cross_orient hmv hanti (fun h => ha.sign hb hF (hbb.symm.trans h) : χ b₀ ≠ χ b₂) hD hP
  let s:= -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n
  have ht:=hmv.as_hand he hb hg
  have h' (g:G₂) : (-roll θ (r₀ i) (η i) u n)
      (twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ g) + s g = 0 := by
    change -(roll θ (r₀ i) (η i) u n ∘ twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹) g + s g = 0
    rw [hg,neg_add_cancel]
  have hlocal := pair_place (m:=m) b₂ b₀ D' h'
  have hnear := hY.at_place ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹
  rw [hlocal] at hnear
  let R:Board (m:k₂) s e:=⟨_,fun g j => hnear.apt g (return_inside he hb g) j⟩
  have hR (l) : (2:ℕ)^e • R.val l=branchAt m b₀ (P (-l)) := by
    change (2:ℕ)^e • branchAt m b₀ (D' (-l))=_
    rw [←map_nsmul,hD]
  have heq := fun x:cutGroup χ => roll_actual A ht' hψ'' u hheight L₀ j x.val x.property
  let a := L₀.unbeam u j (height (r₀ i))
  let M := dial L₀ hj
  refine ⟨mirrorLedger M a hY 1,mirrorLedger_near M a hY 1,mirrorLedger_cap M a hY 1,?_,?_,?_⟩
  · intro x y t
    dsimp only
    rw [←heq x]
    exact mirrorLedger_law M a hY hw 1 x y t
  · have hc := price_at M a hY b₂⁻¹ loc (fun _ => rfl) (fun σ => congrFun hg σ)
      R (fun g j=>congrFun (congrFun hlocal g) j) hw ht (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) (hpay hw ht R hR)
    exact (congrArg (fun l=>PricedAt (n+1) e _ loc l (mirrorLedger M a hY 1)) (funext heq)).mp hc
  · refine ⟨P,D',hD,hP,hB,fun x t=>?_⟩
    rw [mirrorLedger_apply]
    simp only [one_mul] <;> rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "DX" => ℕ×ℕ

theorem tracks_of_dossier {χ:Quad ℚ} {m:ℚ} {R:Type} [CommRing R] [Algebra O R]
    (u:Ultrafilter ℕ) (r:ℕ→ℕ) (μ:ℕ→cutGroup χ→R)
    {P:ℕ→ℕ→(cutGroup χ→R→+Geom m)→Prop}
    (hp:∀e:ℕ,∀ᶠ i in (u:Filter ℕ),∃g:cutGroup χ→R→+Geom m,
      (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
      (∀x y t,g (x*y) t=g x t+act m x.val (g y (μ i x*t))) ∧ P e i g) :
    ∃g:DX→cutGroup χ→R→+Geom m, Tracks (twin r u) (fun j=>j.1+1) (μ ∘ Prod.snd) g ∧
      ∀ᶠ j in (twin r u:Filter DX),P (j.1+1) j.2 (g j) := by
  let Q := fun j:DX => fun g:cutGroup χ→R→+Geom m =>
    (∀t,Loc (fun x=>g x t)) ∧ (∀x t,(2:ℕ)^(j.1+1) • g x t=0) ∧
    (∀x y t,g (x*y) t=g x t+act m x.val (g y (μ j.2 x*t))) ∧ P (j.1+1) j.2 g
  have hw:∀ᶠ j in (twin r u:Filter DX),∃g,Q j g :=
    (twin_iff r u _).mpr (Eventually.of_forall fun i=>hp (r i + 1))
  have hx (j:DX) : ∃g,(∃w,Q j w) → Q j g := by
    by_cases hj:∃g,Q j g
    · exact ⟨_,fun _ => hj.choose_spec⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose g hg using hx
  have hP:=hw.mono hg
  exact ⟨g,⟨hP.mono fun _ h=>h.1,hP.mono fun _ h=>h.2.1,
    hP.mono fun _ h=>h.2.2.1⟩,hP.mono fun _ h=>h.2.2.2⟩

end ReciprocalSums.DescentCohomology.Shore
end

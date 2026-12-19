import ReciprocalSums.DescentCohomology.CTGauge
import ReciprocalSums.Descent.SplitPrimes.Unit
import ReciprocalSums.Descent.SplitPrimes.Gauss

/-!
# The same conductor, full coordinate and actual integral cross rows
No power series lifting across heights is assumed.  The multiplier
2^(n+3) in the last line of SignedDisk is the actual Gauss product,
not a unit.  The choice of a place occurs once, before the height.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Quay QSeries.Wheel QSeries.Jet
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open NumberField Filter ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct

local notation "K₂" => ℂ_[2]

variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {m ε δ:ℚ} {M:Model}
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {L:PeriodPair} {α β:ℂ} {σ:ℂ→+*K₂}

theorem same_fibre {A:Type} [CommRing A] {p N n:ℕ}
    {f:Form p N} {o:Oriented A f} {e:A→+*ℤ_[2]} (D H:Fibre e o n) : D=H := by
  obtain ⟨⟨l,r,_,_⟩,hl,hr⟩ := D
  obtain ⟨⟨l',r',_,_⟩,hl',hr'⟩ := H
  change l = (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic.red (n+2)).comp e at hl
  change l' = (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic.red (n+2)).comp e at hl'
  change r = (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic.red (n+2)).comp (e.comp o.twin) at hr
  change r' = (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic.red (n+2)).comp (e.comp o.twin) at hr'
  subst l l' r r'
  rfl

def SignedDisk (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ) (σ:ℂ→+*K₂)
    (δ:ℚ) (G:Geom m→+K₂) (a:ClassGroup (𝓞 W)→ℤ_[2]) (D:Fibre X.S.e X.o (n+1)) : Prop :=
  let Y := read ιc M m ∘ D.genuine X.πN X.R
  (∀ j,Y (twin n j) = -Y j) ∧
  (∀ j,‖Tube.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤1 ∧ ‖G (Y j)‖≤1) ∧
  (∃ b:ℕ→ℤ_[2], X.Marked b ∧
    ∃ τ:ℕ→Disk (𝓞 W) (n+1) ≃ Disk (𝓞 W) (n+1), Acts D X.πN X.R τ ∧
      (∀ r∈tame N,∀ j,coord a (τ r j)=coord a j + red (n+1) (-b r)) ∧
      ∀ j, ‖onDisk τ (picked σ ∘ D.genuine X.πN X.R) j (tree (tame N).toList) -
         G (Y j)‖≤2/3) ∧
  ∃ b:ZMod (2^(n+1))→ℤ_[2],
    (∀t, algebraMap ℚ_[2] K₂ (b t:ℚ_[2]) = cross (coord a) (G ∘ Y) t) ∧
    ∀ (η:AddChar (ZMod (2^(n+1))) K₂) (ζ:AddChar (R (n+1)) K₂),
    η.IsPrimitive → ζ.IsPrimitive →
    (2:K₂)^(n+3)*paired η ζ a G Y = ∑t,η t * algebraMap ℚ_[2] K₂ (b t:ℚ_[2])

theorem signed_disk (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (s:Sample k ε m)
    (hp:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (support:supports m N) (he:WP.lam L α β=(m:ℂ))
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:Match E M m δ N)
    (hσ:∀ x, σ (X.o.i x)=incl (X.S.e x))
    (hc:(tame N).toList.prod^2 ∣ N)
    (ha:Labels (e:=X.S.e) (o:=X.o) X.R a)
    {b':cutGroup χ→ℤ_[2]} (law:∀g,Law ιc X.o X.S.e X.πN X.R a g (b' g))
    {G:Geom m→+K₂} (hG:Calibrated (σ.comp ιc) δ G) :
    ∃ n₀:ℕ, ∀ n:ℕ, n₀≤n → ∀ D:Fibre X.S.e X.o (n+1), SignedDisk X M ιc σ δ G a D := by
  obtain ⟨b,hb⟩ := X.marked hu
  obtain ⟨_,_,hall⟩ := X.shifts hb hu
  have hf : Fans X.πN := by
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hb r hr
    exact ⟨h,P,hP⟩
  obtain ⟨n₀,hn₀⟩ := read_odd (o:=X.o) (S:=X.S) (q:=q)
    E hN support s he hd hδ h hσ hp hf hu hc
  refine ⟨n₀,?_⟩
  intro n hn D
  obtain ⟨D',γ,τ',hact⟩ := hall (n+1)
  have heq := same_fibre D' D
  subst D'
  let τ := fun r => (γ r).symm
  have hτ : Acts D X.πN X.R τ := by
    intro r hr
    obtain ⟨h,P,hP,hd',_⟩ := hact r hr
    refine ⟨b r,?_⟩
    rw [twig,dite_eq_left h,show Head.part X.πN h=P.l from hP.symm]
    exact hd'
  obtain ⟨hhalf,hread⟩ := hn₀ n hn D X.R ιc τ hτ
  let Y := read ιc M m ∘ D.genuine X.πN X.R
  have hi (j : Disk (𝓞 W) (n+1)) :
      ‖(picked σ ∘ D.genuine X.πN X.R) j‖≤1 :=
    (crossed X.o X.S hσ hp X.even D X.R j).1.le
  have ht (j) : ‖Tube.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤1 := by
    have htest := sub_norm_le (disk_bdd τ _ hi j (tree (tame N).toList))
      ((hread j).trans (by norm_num : (2:ℝ)/3≤1))
    rw [sub_sub_cancel] at htest
    exact htest
  have hg : ∀g:cutGroup χ,∃ t, Shift (coord a) Y g t :=
    fun g => ⟨_,(law g).shift M m D⟩
  choose b₀ hb₀ using integral_cross hG hg hχ hs ht
  refine ⟨hhalf,fun j=>⟨ht j,hG.bounded (ht j)⟩,⟨b,hb,τ,hτ,?_,?_⟩,b₀,hb₀,?_⟩
  · intro r hr j
    obtain ⟨_,_,_,hd',_⟩ := hact r hr
    have hj := translated D X.πN X.R ha X.even hu hd' (τ r j)
    rw [show γ r (τ r j)=j by simp [τ]] at hj
    rw [map_neg,hj,add_neg_cancel_right]
  · intro j
    have he' := (hG (Y j) (ht j)).2
    rw [norm_sub_rev] at he'
    have h₀ := (hread j)
    change ‖onDisk τ _ j _ - Tube.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤2/3 at h₀
    have hx := add_norm_le h₀ (he'.trans (by norm_num : (1:ℝ)/2≤2/3))
    rw [sub_add_sub_cancel] at hx
    exact hx
  · intro η ζ hη hζ
    simp only [hb₀,spectral_pair (Nat.succ_pos n) hη hζ,Y]

def Moored (χ:Quad ℚ) (m δ:ℚ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ)
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ σ:ℂ→+*K₂, (∀ x, σ (X.o.i x)=incl (X.S.e x)) ∧
  ∃ G:Geom m→+K₂, Calibrated (σ.comp ιc) δ G ∧
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^0*(u.val*(ψ g).toAdd))) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+1),
        let Y := read ιc M m ∘ D.genuine X.πN X.R
        SignedDisk X M ιc σ δ G a D ∧
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) 0 u ψ a X ιc M V c D ∧
        ∀ (θ:AddChar (ZMod (2^(n+1))) K₂), θ.IsPrimitive →
        ∃ η:AddChar (ZMod (2^(n+1))) K₂, η.IsPrimitive ∧ Down 0 (n+1) u η θ ∧
          sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0 ∧
          ∀ (O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
            [IsAdicComplete (maximalIdeal O) O] (hi:Irreducible (2:O))
            (κ:O→+*K₂), Function.Injective κ →
          ∃ π:RootRing O n→+*K₂, Function.Injective π ∧
            (∀x:O, π (AdjoinRoot.of (shift O n) x)=κ x) ∧ π (character O n)=θ 1 ∧
          ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
            (P:Split (𝓞 W) (l i))
            (H:Siblings D X.R a P ((2:ℤ_[2])^0*(u.val*(ψ (v i)).toAdd))),
            let Z := H.trace Y
            Compare (n+1) 0 u ψ (l i) (v i) a Y Z ∧
            ∀ (ζ:AddChar (R (n+1)) K₂) (t:K₂) (B B' U:PowerSeries O) (j:ℕ),
              ζ.IsPrimitive → j+16<2^n → edgeOrder B=j → IsUnit U →
              π (specialize (two_mem hi) n B)=t * paired η ζ a G Y →
              π (specialize (two_mem hi) n B')=
                π (specialize (two_mem hi) n U) * t * paired η ζ a G Z →
              edgeOrder B'=↑(j+16:ℕ)

theorem moored (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (s:Sample k ε m)
    (hp:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (support:supports m N) (he:WP.lam L α β=(m:ℂ))
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:Match E M m δ N)
    (hc:(tame N).toList.prod^2 ∣ N)
    (hM:Param M m hN 0 V c) (hX:Realized χ m M X ιc)
    (hg:Gauged χ m p ψ l v) : Moored χ m δ ψ l v X M ιc V c := by
  obtain ⟨σ,hσ⟩ := Tate.place X.S X.o
  have hδ' : ‖(δ:K₂)‖≤1 := by
    have hv : ‖algebraMap ℚ_[2] K₂ (δ:ℚ_[2])‖ = ‖(δ:ℚ_[2])‖ :=
      PadicComplex.norm_extends' 2 (δ:ℚ_[2])
    rw [map_ratCast] at hv
    exact hv.trans_le hδ
  obtain ⟨G,hG,hall⟩ := hg (σ.comp ιc) δ hd hδ'
  obtain ⟨a,ha,d,u,law,k₀,hdata⟩ := hall N q W X M ιc hN V c hu hM
    (Filter.Eventually.mono h fun _ h => h.1) hX
  have hd₀ := exponent_zero X.S hp X.even hu hχ hs
    (v:=fun g=>u.val*(ψ g).toAdd) (d:=d) law
  subst d
  obtain ⟨k₁,hread⟩ := signed_disk (X:=X) E s hp hχ hs hu hN support he hd hδ h hσ hc ha
    (b':=fun g => (2:ℤ_[2])^0*(u.val*(ψ g).toAdd)) law hG
  refine ⟨σ,hσ,G,hG,a,ha,u,law,max k₀ k₁,?_⟩
  intro n hn
  obtain ⟨D,hdisk⟩ := hdata n (by omega)
  exact ⟨D,hread n (by omega) D,hdisk⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end

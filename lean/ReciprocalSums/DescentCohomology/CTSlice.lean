import ReciprocalSums.DescentCohomology.CTRamLog
import ReciprocalSums.DescentCohomology.CTParcel
import ReciprocalSums.LocalRamification.RamAddress

/-!
# Half projection on the genuine two-coordinate local Galois table

The same chosen embedding and ramified root are used throughout. The tame
phase is trivial on local inertia by the signed relation, while the dyadic
phase is measured by the calibrated unit. No freeness or direct-product
assumption on the image of local Galois is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open CM CM.AxisPair CM.Tate.Wire CM.Dyadic ReciprocalSums.DescentCohomology.Ink
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

variable {K n h:ℕ} {ε m:ℚ} {χ:Quad ℚ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {ζ:A₂}
    {b:cutGroup χ→*Multiplicative O} {c:Oˣ} {ψ:cutGroup χ→*Digit h}

def halfAddress (n h:ℕ) : I (n+1) × I h := (2^n,0)

theorem half_twice (n h:ℕ) : halfAddress n h+halfAddress n h=0 := by
  apply Prod.ext
  · change (2:I (n+1))^n+2^n=0
    rw [←mul_two,←pow_succ]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(n+1))
  exact add_zero (0:I h)

def oddRow (m:ℚ) (Y:I (n+1)×I h→Geom (m:k₂)) (i:I (n+1)×I h) :=
  Y i-Y (i+halfAddress n h)

def framed (m:ℚ) (Y:I (n+1)×I h→Geom (m:k₂)) (i:I (n+1)×I h) :=
  (2:ℕ)^(n+1+2) • oddRow m Y i

def inertiaAddress (c:Oˣ) (n h:ℕ) : I n→+I n × I h where
  toFun i:=(red n c.val*i,0)
  map_zero' := Prod.ext (mul_zero _) rfl
  map_add' i j := Prod.ext (mul_add _ i j) (add_zero _).symm

theorem shifted_frame {Y:I (n+1)×I h→Geom (m:k₂)}
    {t:G₂→Multiplicative (I (n+1)×I h)} (hs:Shift t Y) :
    Shift t (framed m Y) := by
  intro g i
  change actHom (m:k₂) g ((2:ℕ)^(n+1+2) • (Y i-Y (i+halfAddress n h)))=_
  rw [map_nsmul,map_sub]
  change (2:ℕ)^(n+1+2) • (act (m:k₂) g (Y i)-act (m:k₂) g (Y (i+halfAddress n h)))=_
  rw [hs,hs,add_right_comm i (halfAddress n h)]
  rfl

theorem frame_flip (Y:I (n+1)×I h→Geom (m:k₂)) (i:I (n+1)×I h) :
    framed m Y (i+halfAddress n h)= -framed m Y i := by
  unfold framed oddRow
  rw [add_assoc i (halfAddress n h) (halfAddress n h),half_twice,add_zero,←smul_neg,neg_sub]

theorem marked_frame (hs:Splits χ) (a:GI)
    (he:∀z:ZI,ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (s:Sample K ε m)
    {Y:I (n+1)×I h→Geom (m:k₂)}
    (hy:Shift (branchMap hs a (Angle.both (n+1) b ψ)) Y)
    (ht:∀g∈inertia,localShift hs a ψ g=1) :
    HalfLine m ζ (framed m Y) := by
  have hs' := shifted_frame hy
  have move (g:G₂) (hg:g∈inertia) (i:I (n+1)×I h) :
      act (m:k₂) g (framed m Y i)=
        framed m Y (i+(red (n+1) (localShift hs a b g).toAdd,0)) := by
    rw [hs']
    change framed m Y (i+(red (n+1) (localShift hs a b g).toAdd,(localShift hs a ψ g).toAdd))=_
    rw [ht g hg]
    rfl
  have fixed (i:I (n+1)×I h) (g:G₂) (hg:g∈inertia) (hx:g ζ=ζ) :
      act (m:k₂) g (framed m Y i)=framed m Y i := by
    rw [move g hg,(axis_shift hs a he hb hζ hg).1 hx]
    exact congrArg (framed m Y) (add_zero i)
  have flip (i:I (n+1)×I h) (g:G₂) (hg:g∈inertia) (hx:g ζ= -ζ) :
      act (m:k₂) g (framed m Y i)= -framed m Y i := by
    rw [move g hg,(axis_shift hs a he hb hζ hg).2.1 hx]
    exact frame_flip _ _
  refine ⟨?_,fixed,flip,?_⟩
  · intro i
    have step (g:G₂) (hg:g∈inertia) :
        act (m:k₂) g (oddRow m Y i)=
          oddRow m Y (i+(red (n+1) (localShift hs a b g).toAdd,0)) := by
      change actHom (m:k₂) g (Y i-Y (i+halfAddress n h))=_
      rw [map_sub]
      change act (m:k₂) g (Y i)-act (m:k₂) g (Y (i+halfAddress n h))=_
      rw [hy,hy,add_right_comm i (halfAddress n h)]
      change oddRow m Y (i+(red (n+1) (localShift hs a b g).toAdd,(localShift hs a ψ g).toAdd))=_
      rw [ht g hg]
      rfl
    change thin m ((2:ℕ)^(n+1+2) • oddRow m Y i)
    apply ram_thin s hζ
    · intro g hg hx
      rw [step g hg,(axis_shift hs a he hb hζ hg).1 hx]
      exact congrArg (oddRow m Y) (add_zero i)
    intro g hg hx
    rw [step g hg,(axis_shift hs a he hb hζ hg).2.1 hx]
    change oddRow m Y (i+halfAddress n h)=_
    unfold oddRow
    rw [add_assoc i (halfAddress n h) (halfAddress n h),half_twice,add_zero,neg_sub]
  intro i g hg hx
  rw [move g hg,(axis_shift hs a he hb hζ hg).2.2 hx]
  exact congrArg (framed m Y) (add_zero i)

theorem marked_translate (hs:Splits χ) (a:GI)
    (he:∀z:ZI,ρ z=0 ↔ ‖emb a (algebraMap ZI AA z)‖<1)
    (hb:∀w i,Rotor ρ w i→(b i).toAdd=c.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    {u:I (n+1)→Tate.U (n+1)} {g:I (n+1)→G₂} (M:High.Mark ζ u g)
    {Y:I (n+1)×I h→Geom (m:k₂)}
    (hy:Shift (branchMap hs a (Angle.both (n+1) b ψ)) Y)
    (ht:∀g∈inertia,localShift hs a ψ g=1) (t:I (n+1)) (i:I (n+1)×I h) :
    act (m:k₂) (g t) (framed m Y i)=framed m Y (i+inertiaAddress c (n+1) h t) := by
  rw [shifted_frame hy]
  change framed m Y (i+(red (n+1) (localShift hs a b (g t)).toAdd,
    (localShift hs a ψ (g t)).toAdd))=_
  rw [ht _ (M.quiet t),send_digit hs a he hb hζ (M.quiet t) (u t) (M.root t),M.index]
  rfl

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

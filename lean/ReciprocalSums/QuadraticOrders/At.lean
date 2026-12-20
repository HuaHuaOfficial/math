import ReciprocalSums.Frobenius.InertiaBits
import ReciprocalSums.QuadraticOrders.Power
import ReciprocalSums.QuadraticOrders.Ratio

/-! Arithmetic of one sequence. Every conclusion uses the same
    degree-one residue map as the absolute Frobenius lift. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.TameSymbols ReciprocalSums.QuadraticOrders Filter ReciprocalSums.Frobenius
open scoped Classical Pointwise Topology
variable {d r n : ℕ}
    {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {δ ω α : A} {f : A →+* ZMod r} {a b : ℤ} {S : Finset ℕ}

structure PrimeAt [Fact r.Prime] (e : A →+* ZI) (δ α : A) (n : ℕ) (S : Finset ℕ)
    (σ : GI) (f : A →+* ZMod r) (x : A) : Prop where
  lift : LiesAbove e f σ
  fixed : ∀ y : A, σ • e y=e y
  prime : r.Prime
  mod8 : r%8=1
  odd : Odd n
  principal : (RingHom.ker f)^n=span {x}
  norm : Algebra.norm ℤ x=(r:ℤ)^n
  primary : (8:A)∣x-1
  conjugate : ¬IsSquare (f (bar A x))
  ramified : ¬IsSquare (f δ)
  dyadic : IsSquare (f α)
  quartic : IsSquare (2:ZMod r) ∧ ∀ a : ZMod r, a^4≠2
  two_root : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a
  two_ratio : ∃ z : ZMod r, z^2=f α/f (bar A α) ∧ ¬IsSquare z
  symbols : ∀ q ∈ S, ¬IsSquare (q:ZMod r)
  ratios : ∀ q ∈ S, ∀ y : A, Algebra.norm ℤ y=(q:ℤ)^n → ¬IsSquare (f y/f (bar A y))

variable [Fintype (ClassGroup A)] {w t : ZI} {τ : GI}
    {p : ℕ → ℕ} {u g : ℕ → GI} (e : A →+* ZI)

theorem prime_at (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ)
    (hw : w^2=e δ) (ht : t^4=2) (hS : ∀ q ∈ S, Tested d q)
    (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Signs (e δ) w t S (u i))
    (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ)) :
    let h := Fintype.card (ClassGroup A)
    ∃ α : A, dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
      ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A), PrimeAt e δ α h S (g i) f x := by
  obtain ⟨α,b,hα,hn,ha,he,hao,hbo⟩ := generator hd (by omega) hδ hω
  refine ⟨α,hα,hn,?_⟩
  filter_upwards [selected_bits e hp hu hg hd hδ hw ht hn hS,cyclo_limit hp hu hg 3,
    fixed_base hp hu hg] with i hi hr hb
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨f,hl,hd',ha',⟨z,hz,hz'⟩,hs⟩ := hi
  have hr8 : p i%8=1 := hr
  obtain ⟨ho,x,hx,_⟩ := powered_place hd hδ hω f
  obtain ⟨y,hy,hyN,hy8,hys⟩ :=
    primary_power hd hm hd7 hδ hω hr8 ho hn ha he hao hbo hd' ha' hx
  exact ⟨this,f,y,hl,base_action e hd hδ _ hb,(hp i).1,hr8,ho,hy,hyN,hy8,hys,hd',ha',
    quartic hr8 hz hz',⟨z,hz,hz'⟩,ratio_two hr8 ho hn hz hz' ha',hs,
    fun q hq _ hy => ratio_norm ho hy (hs q hq)⟩

end ReciprocalSums.Primary

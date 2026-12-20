import ReciprocalSums.LocalEstimates.Split
import ReciprocalSums.Descent.SplitPrimes.Joint
import ReciprocalSums.CMForms.CMReading

/-! Put each split label on its own primitive line, before any inert primes are
picked.  The comparison uses the actual Hilbert slice; no substitution of the
dyadic deck for the joint one is allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}


open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {ι:Type} {K:Type} [CommGroup K] {Δ:Distribution χ K}
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good

variable {v w:A} [Fact q.Prime]

theorem primitive_coord (h:Runs H v w) (hp:0<AxisPair.det (o.i v) (o.i w))
    (a b:ℤ) (hu:a=1 ∨ b=1) (k:ℕ) : Primitive H ((a:A)*v+(b:A)*w) k := by
  refine ⟨(h _).mpr ⟨a,b,rfl⟩,?_⟩
  intro p hh _ x hx he
  obtain ⟨i,j,rfl⟩ := (h _).mp hx
  have hv : ((a-(p:ℤ)*i:ℤ):A)*v+((b-(p:ℤ)*j:ℤ):A)*w=0 := by
    push_cast
    linear_combination he
  obtain ⟨hi,hj⟩ := AxisPair.independent hp hv
  have hd : (p:ℤ) ∣ 1 := by
    rcases hu with ha|hb
    · exact ⟨i,ha.symm.trans (sub_eq_zero.mp hi)⟩
    · exact ⟨j,hb.symm.trans (sub_eq_zero.mp hj)⟩
  exact hh.not_dvd_one (by exact_mod_cast hd)

theorem ladder_slice_le {P:Split A q} {x:Option (ZMod q)} {y:A}
    (hy:y∈Hilbert.slice P H x) : ladder H y q ≤ Hilbert.slice P H x := by
  rintro _ ⟨i,z,hz,rfl⟩
  have ht : (q:A)*z∈Hilbert.slice P H x := by
    rw [Hilbert.slice_mem,←nsmul_eq_mul,map_nsmul]
    exact ⟨H.nsmul_mem hz _,by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]⟩
  rw [←zsmul_eq_mul]
  exact (Hilbert.slice P H x).add_mem ((Hilbert.slice P H x).zsmul_mem hy i) ht

theorem primitive_slice (h:Runs H v w) (hp:0<AxisPair.det (o.i v) (o.i w))
    {P:Split A q} (hi:Hilbert.Supplies P H) (x:Option (ZMod q)) :
    ∃y:A,(∀ k,Primitive H y k) ∧ ladder H y q = Hilbert.slice P H x := by
  obtain ⟨E,hE⟩ := Hilbert.arrange P hi h
  have hz := hE x
  cases he:E x with
  | none =>
    rw [he] at hz
    change Runs _ ((q:A)*v) w at hz
    refine ⟨w,fun k=>?_, le_antisymm (ladder_slice_le hz.second) ?_⟩
    · simpa using primitive_coord h hp 0 1 (Or.inr rfl) k
    intro t ht
    obtain ⟨i,j,rfl⟩ := (hz _).mp ht
    rw [←zsmul_eq_mul,←zsmul_eq_mul]
    exact (ladder H w q).add_mem ((ladder H w q).zsmul_mem (ladder.contains w q h.first) i)
      ((ladder H w q).zsmul_mem (ladder.first _ _ _) j)
  | some l =>
    rw [he] at hz
    let y := v+(l.val:A)*w
    change Runs _ y ((q:A)*w) at hz
    refine ⟨y,fun k=>?_, le_antisymm (ladder_slice_le hz.first) ?_⟩
    · simpa [y] using primitive_coord h hp 1 (l.val:ℤ) (Or.inl rfl) k
    intro t ht
    obtain ⟨i,j,rfl⟩ := (hz _).mp ht
    rw [←zsmul_eq_mul,←zsmul_eq_mul]
    exact (ladder H y q).add_mem ((ladder H y q).zsmul_mem (ladder.first _ _ _) i)
      ((ladder H y q).zsmul_mem (ladder.contains y q h.second) j)

variable {τ:Γ ℚ} {U:Axes (Geom m)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

theorem line_at (δ:DyadicAt r π) (ho:r%8=7) (hd:2∣N) (hf:Fans π)
    (D:Fibre δ.e o (n+1)) (R:Reps A N q) (P:Split A q) (hq:2<q)
    (j:Disk A (n+1)×(ZMod q)ˣ) :
    ∃y:A, let H := D.orbit (R.rep j.1.1).val j.1.2
          (∀ k,Primitive H y k) ∧ ladder H y q = Angle.deep D R P j := by
  obtain ⟨v,w,h⟩ := fits D (J:=R.rep j.1.1) ho hd (R.hN j.1.1) hf j.1.2
  exact primitive_slice h.H h.pos (Hilbert.Supplies.orbit P (R.hq j.1.1) hq) (some j.2.val)


theorem split_plate (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hτ:χ τ= -1) (ht:τ^2=1) (U:Axes (Geom m))
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (R:Reps A N q)
    (P:Split A q) (hq:2<q) (hU:Uniform o ιc M m d (n+1) B₀) :
    ∃(K:Type) (_:CommGroup K) (_:Fintype K) (Δ:Distribution χ K),
      Δ.π.ker=joint χ (fun j=>liftJ ιc (point π o (Angle.deep D R P j))) ∧
      (∀x:cutGroup χ, Δ.π x * Δ.π (reflect χ τ x)=1) ∧
      ∃B:ℕ, (∀j:Disk A (n+1), Transit o π ιc χ (n+1) B (D.orbit (R.rep j.1).val j.2)) ∧
      ∀i:Disk A (n+1)×(ZMod q)ˣ, ∃y:A, let H := D.orbit (R.rep i.1.1).val i.1.2
        (∀ k,Primitive H y k) ∧ ladder H y q = Angle.deep D R P i ∧
        ∀{ι:Type} {a:ℕ} (v:ι→Derivative.Place χ),
          (∀j,Active m r N (max B B₀) (v j)) → (∀j,Pool N (v j).q q) →
          Function.Injective (fun j=>(v j).q) →
          (∀j,∃b,Counted U χ τ r a b (v j).q (v j).frob) →
          Cube U τ r a Δ v (splitSource q o π ιc M m d H y v) := by
  have hq₀ : 0<q := by omega
  choose y hy using line_at δ ho hd hf D R P hq
  have hind (i:Disk A (n+1)×(ZMod q)ˣ) : ∃k:ℕ,0<k∧Contains (Angle.deep D R P i) k := by
    obtain ⟨k,hk,hH⟩ := disk_index D R i.1
    rw [←(hy i).2]
    exact ⟨q*k,Nat.mul_pos hq₀ hk,hH.ladder _ _⟩
  let Z := fun i=>liftJ ιc (point π o (Angle.deep D R P i))
  have hab : ∀i,∀g∈(commutator (cutGroup χ)).topologicalClosure,
      g.val.toRingHom ∘ Z i=Z i := by
    intro i g hg
    obtain ⟨k,hk,hH⟩ := hind i
    obtain ⟨L,u,w,hL,⟨d'⟩⟩ := principal_frame o δ ho ιc
    have hr : Odd r := Nat.odd_iff.mpr (by omega)
    funext l
    fin_cases l
    · exact subgroup_j hL d' hr hχ hk hH g hg
    exact subgroup_j hL d' hr hχ (Nat.mul_pos (NeZero.pos N) hk) (hH.level π) g hg
  obtain ⟨K,hK,hF,Δ,hker⟩ := deck χ Z hab
  obtain ⟨B,hT⟩ := (transits o δ ho hχ hd hf ιc D R).exists
  refine ⟨K,hK,hF,Δ,hker,?_,B,(fun i=>hT i.1 i.2),?_⟩
  · intro x
    rw [mul_comm,←map_mul,←square_ident ht,←MonoidHom.mem_ker,hker]
    intro i
    obtain ⟨k,hk,hH⟩ := hind i
    have hs : χ (τ*x.val)= -1 := by rw [map_mul,show χ x.val=1 from x.property,mul_one,hτ]
    exact Ray.square_pair o δ ho hχ ιc hk hH hs
  intro i
  refine ⟨y i,(hy i).1,(hy i).2,?_⟩
  intro ι a v hv hp hs hc
  obtain ⟨k,hk,hH⟩ := disk_index D R i.1
  have hquiet (j:ι) : Quiet Δ (v j).q := by
    let _ : Fact (v j).q.Prime := ⟨(hv j).prime⟩
    intro g hg
    obtain ⟨k,hk,hc,ρ,hi⟩ := inertia_residue hg
    rw [←MonoidHom.mem_ker,hker]
    intro l
    dsimp only [Z]
    rw [←(hy l).2]
    have hw := (hT l.1.1 l.1.2).base (v j).q ((le_max_left _ _).trans_lt (hv j).large)
      (hv j).cop k ρ
    exact (hw.along (hv j).odd hq₀ (hp j) ((hy l).1 q)).fixes hi
  refine (hT i.1.1 i.1.2).split_cube hq₀ hp (le_max_left _ _) hv hs (hy i).1 hH hk
    δ ho hχ ?_ hc hquiet hU (le_max_right _ _)
  intro g hg
  rw [hker] at hg
  rw [(hy i).2]
  exact hg i

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

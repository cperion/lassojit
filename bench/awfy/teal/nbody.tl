-- AWFY NBody in strict Teal: 5-body solar system simulation (energy at n=250000: -0.16908598899093).
local PI: number = 3.141592653589793
local SOLAR_MASS: number = 4.0 * PI * PI
local DAYS_PER_YEAR: number = 365.24

local record Body
  x: number
  y: number
  z: number
  vx: number
  vy: number
  vz: number
  mass: number
end

function Body.new(x: number, y: number, z: number, vx: number, vy: number, vz: number, mass: number): Body
  return {
    x = x, y = y, z = z,
    vx = vx * DAYS_PER_YEAR,
    vy = vy * DAYS_PER_YEAR,
    vz = vz * DAYS_PER_YEAR,
    mass = mass * SOLAR_MASS,
  }
end

local function create_bodies(): {Body}
  local bodies: {Body} = {
    Body.new(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
    Body.new(4.8414314424647209, -1.16032004402742839, -0.103622044471123109,
             0.00166007664274403694, 0.00769901118419740425, -0.0000690460016972063023,
             0.000954791938424326609),
    Body.new(8.34336671824457987, 4.12479856412430479, -0.403523417114321381,
             -0.00276742510726862411, 0.00499852801234917238, 0.0000230417297573763929,
             0.000285885980666130812),
    Body.new(12.894369562139131, -15.1111514016986312, -0.223307578892655734,
             0.00296460137564761618, 0.0023784717395948095, -0.0000296589568540237556,
             0.0000436624404335156298),
    Body.new(15.3796971148509165, -25.9193146099879641, 0.179258772950371181,
             0.00268067772490389322, 0.00162824170038242295, -0.000095159225451971587,
             0.0000515138902046611451),
  }
  local px: number = 0.0
  local py: number = 0.0
  local pz: number = 0.0
  for i = 1, 5 do
    local b: Body = bodies[i]
    px = px + b.vx * b.mass
    py = py + b.vy * b.mass
    pz = pz + b.vz * b.mass
  end
  local sun: Body = bodies[1]
  sun.vx = -px / SOLAR_MASS
  sun.vy = -py / SOLAR_MASS
  sun.vz = -pz / SOLAR_MASS
  return bodies
end

local function advance(bodies: {Body}, dt: number)
  for i = 1, 5 do
    local ib: Body = bodies[i]
    for j = i + 1, 5 do
      local jb: Body = bodies[j]
      local dx: number = ib.x - jb.x
      local dy: number = ib.y - jb.y
      local dz: number = ib.z - jb.z
      local dsq: number = dx * dx + dy * dy + dz * dz
      local dist: number = math.sqrt(dsq)
      local mag: number = dt / (dsq * dist)
      local jm: number = jb.mass * mag
      local im: number = ib.mass * mag
      ib.vx = ib.vx - dx * jm
      ib.vy = ib.vy - dy * jm
      ib.vz = ib.vz - dz * jm
      jb.vx = jb.vx + dx * im
      jb.vy = jb.vy + dy * im
      jb.vz = jb.vz + dz * im
    end
  end
  for i = 1, 5 do
    local b: Body = bodies[i]
    b.x = b.x + dt * b.vx
    b.y = b.y + dt * b.vy
    b.z = b.z + dt * b.vz
  end
end

local function energy(bodies: {Body}): number
  local e: number = 0.0
  for i = 1, 5 do
    local ib: Body = bodies[i]
    e = e + 0.5 * ib.mass * (ib.vx * ib.vx + ib.vy * ib.vy + ib.vz * ib.vz)
    for j = i + 1, 5 do
      local jb: Body = bodies[j]
      local dx: number = ib.x - jb.x
      local dy: number = ib.y - jb.y
      local dz: number = ib.z - jb.z
      local dist: number = math.sqrt(dx * dx + dy * dy + dz * dz)
      e = e - (ib.mass * jb.mass) / dist
    end
  end
  return e
end

local function main(n: integer): number
  local bodies: {Body} = create_bodies()
  for i = 1, n do
    advance(bodies, 0.01)
  end
  return energy(bodies)
end

return main

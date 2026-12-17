local function body(x, y, vx, vy) return { x = x, y = y, vx = vx, vy = vy } end
local function step(b, dt)
  b.vx = b.vx - dt * b.x; b.vy = b.vy - dt * b.y
  b.x = b.x + dt * b.vx; b.y = b.y + dt * b.vy
end
return function(n)
  local bodies = { [0] = body(0.5, 0.0, 0.0, 0.25), body(1.0, 0.0, 0.0, 1.0), body(-1.0, 0.5, 0.0, -1.0), body(0.0, 2.0, 0.5, 0.0) }
  for _ = 0, n - 1 do for i = 0, 3 do step(bodies[i], 0.01) end end
  local sum = 0.0
  for i = 0, 3 do sum = sum + bodies[i].x + bodies[i].y end
  return sum
end
